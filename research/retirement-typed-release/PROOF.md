# Typed release, guard-local invalidation, and exact publication semantics

## Fixed defensive model and two separate claims

This is a state-machine theorem and a conditional exporter
composition, not a new KEM, hardware implementation or deployed
security claim. One enrollment fixes a unary retirement graph and a
public authority roster. Object retirement is irreversible under
trusted quiescent seed replacement, atomic erase and no rollback.
Use the prior cap-free basis rank theorem (archive SHA-256
287f0f130b78bd3361a242ec847e15dd71340548be5d61cceb721e9f266c4e0c)
for the computational layer. The trusted publication authority
observes classical calls from arbitrary concurrent agents,
including quantum computation outside the interface.

Fix a canonical scope
L=(enrollment, principal, session INSTANCE, object, operation,
relevant grant-version coordinates). A session instance is never
reused for a later login under the same visible name. A grant
version may intentionally define a new export; a scope is not a
single data key reusable across multiple sessions. Applications
requiring the same payload-decryption key across recipients must
keep that common key inside the custodian and separately model
its protected use, not hand it out as a typed export.

Public authenticated policy gives a finite footprint D(L) of guard
atoms, e.g. live object, live session bound to principal, and
principal/object role. Each guard has an enabled bit and a
monotone generation, changed whenever its authorization is
invalidated or restored. Object retirement is never restored.
Generations do not wrap; if finitely represented, exhaustion
fails closed. A nondependent change touches no atom in D(L).

We prove (A) an exact authorization invariant for atomic
publication, and (B) a separate conditional key-separation reduction.
No QPRF is needed for (A); an authorization invariant alone says
nothing about keys already retained by agents.

## Authorization state and operations

A request capability is authenticated and nontransferable to a
different authenticated principal/session. It binds the canonical
scope, exact generation vector for D(L), and a unique one-use
request ID. The receiving route is likewise bound to that
principal/session and instance. A protected Prepare can verify and
derive a result before the request is ready to emit. It creates
only private pending state, never a decryptable agent response.
Replaying or holding a ticket does not itself authorize a release.

There are two shared, serialized authority transitions:

1. **Guard update.** Revoke, close a session, or retire object:
   change the applicable guard state and advance its generation.
   Re-grant may re-enable a reversible guard with a fresh generation.
   For object retirement the stable graph state is updated in the
   same trusted atomic boundary before later quiescent snapshot.
2. **Publish.** In ONE linearizable trusted transition:
   validate the authentic bound caller and recipient, exact request
   scope, every relevant enabled bit and generation, and the
   request ID's unspent status. On success atomically mark that
   ID spent and release the result to the recipient-bound sink,
   which is the first irreversible agent-accessible publication.
   On failure do not publish; erase or disable the pending result.

Unrelated computation need not hold an authorization lock.
An untrusted staging queue is harmless only if it contains
unusable opaque results and must pass this final gate. A
recipient may not recover an already decryptable plaintext from
a mere queue before this step. Latest state availability assumes
durable truthful inputs and a scheduled operator; the theorem
does not promise service through arbitrary crashes or denial.

## Safety, freshness, and guard-local noninterference

In the serialized shared-transition order, at each successful
publication all relevant guards were enabled with exactly the
generations signed into the request, and the authenticated
recipient and request identity were correct. Induct on transitions:
guard updates mutate only their declared state; the sole
irrevocable disclosure operation checks that actual current state.
The unique request ID can publish at most once while its durable
spent state is preserved. A revocation before publication prevents
the pending request from publishing even when Prepare finished
earlier. Re-grant cannot resurrect it, because an old generation
does not match the fresh one. Distinct concurrent copies of one
ID can both derive privately but at most one can publish.

A different guard not in D(L) cannot by itself invalidate the
request. More generally, a guard write outside D(L) commutes
with its Publish as to (a) whether that Publish emits, (b) the
role/recipient of its output, (c) current guard/spent states after
both, and (d) that recipient's projected value transcript, for
fixed request data and the same underlying secret context.
The proof is disjoint updates and absence of that guard in the
read set of Publish, not a claim of independent runtime timing
or scheduler outcomes. Different request IDs and disjoint
dependent coordinates can be interleaved without a global
invalidation epoch. Shared resource contention, priority,
metadata and losses could be observable in another model.

This footprint is tight in the following read model. If a
certain independently mutable guard can invalidate L, and a
validator reads neither that guard nor any authenticated
state summary that changes with it, compare two states differing
only by that guard change while preserving the same unspent
request. Its observable validation input is identical. Availability
before the change and no unauthorized publication afterward
are incompatible with accepting/rejecting deterministically
from those same inputs. This does not rule out exact trusted
aggregate summaries instead of separate reads.

A no-resurrection generation scheme likewise needs R+1
distinguishable freshness states for R+1 possible enabled
generations of one guard when it must accept a legitimate
unused current-generation request and reject unused preceding
requests without a distinct external witness. Hold all other
relevant state fixed in the comparison and archive one unused
request from each enabled epoch. Reusing a freshness state would
make one archived request indistinguishable from its original
acceptable input. This applies to the whole relevant observation,
not necessarily a dedicated numeric register. It excludes replay
reuse via a permanently fresh caller/session identity that already
supplies this distinction.

## Exactly what replay, snapshot, and revocation mean

Arbitrary replay of authentic tickets and opaque prepared data is
allowed. The trusted egress tests current guard/generation and spent
state irrespective of earlier authentication. On a crash either
recover the genuine current committed state, or fail closed.
Use the previous regime-appropriate monotonic anchor theorem
(archive SHA-256
c302f1a29e7ab5567d4c6a49159e7f83907fde3763fee78ff8c465a2404c5190)
and valid exact-image binding. If all alternatives are already
bootable, a plain depth certificate is not a committed-choice
witness. Every relevant guard generation, the current enrollment,
spent identity state, and applicable atomic publication record
must be inside the enforced monotonic recovery boundary (or
covered by durable independent trusted evidence). Replaying
immutable authentic public route bytes alone does not change a
guard. The theorem does not claim an anchor protects fields
left in replayable state.

Scope of **raw** exposure: only the specified approved quiescent
resident derivation seed values, not the idempotence/authenticator
keys, monotonic-state integrity, protected pending scratch, or
plaintext of opaque state records. Exposed seeds include their
entire cumulative reachable lane closure; old legitimate outputs
are never erased from the receiver's archive. Counts on raw
reachable lanes are imposed for the computational theorem;
the trusted gate invariant itself simply assumes the gate is
not bypassed.

Publication means the first irreversible recipient-accessible
output. No theorem can constrain when a recipient later reads
already-published bytes, or prevent a recipient copying an
authorized plaintext. A result put in independently decryptable
external form counts as published then, even if receipt or
documentation occurs later. If prepare emits only an opaque
candidate, later trusted redemption can itself be the egress
linearization point. Performing a last check and then a distinct
unguarded publish is not equivalent to an atomic release.

## Conditional typed key-separation

For an explicit orthogonal privacy layer, start from a cap-free
linear basis architecture whose ENTIRE catalogue base-key row
matrix has full row rank after every permitted raw capture
pattern (the rotating Cauchy family is one instance). Never
publish an unscoped base key B_o or lane cell. Actual scoped
export uses

    W_L = G_(B_o)(TypedExportLabel(L)),

where G is an independently role/domain-separated single-key QPRF,
the canonical label is injective in L, and the base key retains
the same specified length. G may be the same approved primitive
under a distinct role assumption; neither QPRF property is implied
solely by standardization. Distinct request IDs for the SAME scope
do not make distinct keys; privacy treats an ordinary release
under any request ID of a tested scope as direct exposure.
Fields in the actual type, including session instance and operation,
must not be dropped or ambiguously encoded.

Allow a classical adaptive Test of a previously unexposed typed
scope, returning its real word or an independent uniform word.
One may extend to distinct tested scopes with the common test bit.
The exact same typed word must not be otherwise published;
other scopes, including different principals or sessions of the
same object, can all be opened subject to the guard/API policy.
Any challenge used as an actual application encryption key or
plaintext correctness checker changes the game. No authority to
turn a Test into a legitimate release is assumed. As before score
invalid trajectories by a fair coin rather than conditioning on a
possibly challenge-dependent event. An independent authentication
failure adds its own named bound, not secrecy from QPRF.

For a preselected ancestor-closed shield I with enough surviving
basis columns for full catalogue rank, abort fair if raw exposure
touches I. Switch the graph QPRFs topologically as in the prior
proof. Hidden export basis cells are uniformly independent even
given all outside data, paid rows and allowed raw answers in the
final shield hybrid. Full row rank makes the complete base
vector uniformly independent conditioned on that material, so it
can be sampled directly. The assumed trusted protocol never
reports an intermediate base or basis cell, does not branch on
its value, and can generate scoped outputs knowing only G's
evaluations. Replace each object's G table in succession by a
random function over typed labels: its base key is now a uniform
independent PRF key, can be held as an unknown oracle key, and no
lawful request exposes it. Accidental equal raw bit values do not
require conditioning when nothing branches on seed equality:
in the real oracle branch determinism agrees with known-key
evaluation automatically; per-source random tables define the
hybrid. After these switches each still unopened typed label is
a fresh uniform cell independent of all returned other labels
and of the permitted raw responses. The real and dummy Test
worlds have the same scored adaptive transcript by lazy sampling.
Guard decisions depend on public policy, trusted authenticated
identity and prior transcript, not undisclosed key bits.

Apply the prior exact shield sampling and thinning at completion
with beta below the compatible-shield probability for every legal
transcript. For m objects, a common graph per-switch advantage
epsilon_F, common typed per-switch advantage epsilon_G, and
matching resources, one conservative bound is

    Adv <= (2 epsilon_F E|I| + 2 m epsilon_G)/beta

plus any named authentication/sealing errors and nonce terms.
The factor two accounts for separate real and dummy challenge
worlds; no hidden exposure-history factor is omitted. This
bound does not provide indistinguishability if the full base is
handed to an agent, if raw captures span a tested base, or if a
new session label is alleged to heal prior raw seed disclosure.
Raw input repetition/role collisions and authorized plaintexts
are not discussed as if cryptography could revoke them. ML-KEM
provisioning remains external and authentication is independent
of key encapsulation.

## Exact countermodels for stronger statements

The finite checker uses abstract tokens and words, no production
cipher or service.

* With non-atomic egress, Check-true, then Revoke, then detached
  Emit yields a fresh unauthorized output. Rechecking immediately
  before a scheduling gap is still not atomic.
* With a Boolean-only guard, an unused old ticket can pass after
  disable/re-enable, despite no original scope renewal. Monotone
  generation equality rejects it.
* With a rollbackable spent set, a legitimately used ticket
  becomes apparently unused again under an authentic old image.
  If the underlying epoch remains fixed, identity binding does
  not by itself repair loss of that committed spent witness.
* If one base key is directly exported across two authorized
  principal scopes of the same logical object, those outputs are
  equal by definition. Scope separation requires different
  typed cells; a name tag on identical key material is not a
  cryptographic separation.
* Delayed receipt of a pre-revocation publication, and raw
  snapshots of in-flight protected output, are not covered by
  the clean egress theorem. A receipt time is not the publication
  time, and an early plaintext copy is already known.

Classical concurrency context:
[Herlihy and Wing, Linearizability](https://doi.org/10.1145/78969.78972).
For usage/compromise distinctions compare
[Crampton et al., strong key-indistinguishability](https://arxiv.org/abs/1410.5567),
[NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) and
[NIST SP 800-108](https://csrc.nist.gov/pubs/sp/800/108/r1/upd1/final).
The result is the scoped composition and exact countermodels,
not cryptographic or concurrency priority. Replay
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
