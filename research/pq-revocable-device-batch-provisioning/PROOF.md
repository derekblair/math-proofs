# One fresh PQ bootstrap per device batch, with revocation-before-release

## 1. Model, assurance and separate roles

A trusted sender/controller has two logically separate interfaces:
a membership/activation business policy interface that decides which
physical devices to serve, and a protected key-release interface.
A request from an autonomous agent can propose a slot and action;
it does not confer device membership, let the caller install an
endpoint credential, or reveal a device/sender seed or session key.
Current membership checks and the activation decision have one
trusted linearization order. A physical device is represented by its
own independently enrolled, correctly scoped authenticating public
key; the controller has an independent authenticating key. Registration
and policy itself are not under attacker control. A “full endpoint snapshot” in the key game includes all cloneable
working and application key state but not the independently trusted
long-term identity signer or the ability to invoke it for arbitrary
unattested registrations. Otherwise a fresh enrollment can itself
be impersonated. Neither such signing-authority compromise, a
privileged controller snapshot nor permission to export another
endpoint's approved output is claimed survivable.

Per device synchronize bounded named batches with w planned slot
identifiers. Activation can occur in any order, and an admitted device
can open its delivered capsule in any order. A controller emits the
target capsule only to the physically enrolled, presently eligible
roster selected at the activation transaction. Headers and masks may
be public. This provides revocation *before release*, including when
slot setup happened before revocation. Revocation after release tries
to withdraw legitimately disclosed material and is a different,
impossible guarantee. Define one committed activation to mean one
canonical roster/key/slot seal exists, independent of already-delivered
requests. Administrative consistency, transactional slot issuance and
bounded persisted state are trusted, not derived from cryptography.

**Key game:** a fixed named target batch/slot carries a fresh uniform
shared session key K. Give the observer its target header plus K or an
independent uniform candidate. The observer is QPT and snapshot,
issuance, auth, and policy I/O are classical. It observes arbitrary
other establishment and activation transcripts, can learn independent
non-target leaf keys/adjacent session keys, and can re-order delivery
and requests. It may fully expose a device not admitted at the target
(even one initially proposed and later revoked). For each actually
admitted device it may fully snapshot the target batch only after
the device has punctured that slot and deleted application K and
relevant descendants; prior snapshots of independently provisioned
batches and leaf keys unrelated to target are allowed. The one-use
bootstrap private key and raw KEM secret are already erased at every
such allowed full snapshot. No authorized target usage, target key
or equivalent API result is delivered to the observer. Membership at
activation is distinct from post-processing: a currently admitted
device that still holds a live path or application K is not concealed
from a full snapshot; a previously admitted device whose target state
was destroyed can be observed only under the post-erasure condition.
An omitted device does not need to acknowledge erasure for a target
that was never issued to it. The
experiment is key indistinguishability, not safe composition with a
key-dependent visible target payload, testable tag keyed by K, or
application receipt. Outgoing encrypted payload has its own DEM
privacy game; it is not supplied with a candidate key here.

**Authenticity game:** an unauthorized request initially may come
from an arbitrary (even enrolled or agent-authorized) principal.
At a protected honest *uncompromised* target endpoint/slot ask whether
an accepted release was produced by the controller for the same
device, batch, slot, roster epoch, purpose and bound action. Attack
can adaptively replace, replay or delay messages. Trust endpoint
has not leaked a seed permitting target tag derivation before
acceptance, a restriction stronger than merely protecting K.
The controller policy, not its cryptographic credential, is liable
for incorrect grants. Both games use classical external inputs
against QPT computation, not coherent endpoint/agent oracles.

## 2. Construction

Provision one independent one-use KEM keypair at each physical
device per batch. The endpoint signs an injective tuple containing
role, key identity, device, tenant/controller identity, batch,
unique registration challenge, parameters and ephemeral pk.
The controller verifies the authentic registration and uses that pk
for exactly one encapsulation (even on retransmission the same
record is returned), receiving ciphertext C and shared secret s.
Authenticate a controller response binding the same fields and C.
The endpoint verifies it, decapsulates, and consumes the one-use dk.
These signed tuples bind authenticated identities to keys, not
network addresses. No public confirmation under an application key
is emitted. An authorized tag below confirms that the controller and
device derived the same state for that slot.

Both sides initialize an independent binary tree from this s
(roots differ across devices/batches). Internal expansion maps a
k-bit seed to two k-bit domain-labeled child seeds.
To consume a slot, expand only along the path from the maximal
available subtree containing it; keep the sibling seeds and erase
the parent and traversal path. A leaf is expanded with a distinct
label into (P,A) for a one-time k-bit key mask and an independent
MAC key. At all times the persistent secret representation contains
only seeds of the maximal dyadic subtrees of still reachable
slots, not root plus cached derived masks. Puncturing can also
cancel a slot without exposing P. A controller punctures on
activation (including admitted masks it emitted); a device punctures
when accepting the authenticated release and dropping the state used
to recover it. Exact retransmission of the same already-issued
record is permitted, but no new pad use, roster revision or key
for that leaf. Nonadmitted slots may be left pending, then canceled
or erased at policy-controlled batch close. Parent seeds,
vault backups, temporary copies and rederivable bootstrap keys are
considered retained state unless actually absent at snapshots.

A slot activation chooses one fresh uniform K; for each admitted
device d publish M_d=K XOR P_d and a tag computed with A_d on the
canonical public tuple: both roles/context, device, batch, slot,
complete roster and policy epoch, operation, object handle and
M_d. Tag only these public fields; a direct testable tag under K
would invalidate the key game. The device accepts after a verified
tag and current slot eligibility, does its local K derivation, and
irreversibly retires that slot's mask/tag secrets. Suppress output of
K to the requesting agent. Endpoint local durable consume/history
and application completion must not roll back. If public
third-party verifiability is wanted, sign the whole release instead
of pairwise tags; it then uses one online asymmetric signature.
Pairwise MAC mode is endpoint authenticity only, not public
non-repudiation: an authorized or compromised physical device knows
its own tag keys and can manufacture records that would appear to
authenticate on that device. It cannot use that symmetric authority
to impersonate the controller to another independently rooted honest
device. It also learns any common K for sessions it is genuinely
admitted to, so no cross-device secrecy is claimed against malicious
current recipients. A compromised device that is *omitted* at the
target has no target mask under its known pad. Business approvals
from an agent are not KEM/signing/MAC credentials; they only feed
the separately trusted admission policy.

The bootstrap is performed before activation; the online MAC
variant needs neither a KEM nor an asymmetric signature to
activate. It still depends on trusted online policy consultation
before release, and is not an offline revocation mechanism.

## 3. Privacy and authentication reductions

Let e_K be a one-use KEM pseudorandom shared-secret gap given pk,C,
against QPT. Let e_G bound output distinguishing for tree expansion
at a uniform unknown seed, independently for internal/leaf labels,
and e_F bound the leaf MAC PRF against QPT with classical chosen
message/service I/O. The signing trust step is charged e_E for
multi-user bootstrap forgery and e_correct for honest KEM mismatch.
The primitive model only assumes computational pseudorandomness of
publicly specified algorithms with unknown random keys; no ideal
random oracle is required for the tree proof.

For a fixed target d, condition only via an *output indicator* on
d actually participating. The early exposure of a target-containing
ancestor/one-use dk is disallowed whenever that event occurs.
A simulator for this term may stop with event false as soon as
it would need such a forbidden exposure, without guessing the
final roster. Previous exposure of a different root or of any
non-target leaf imposes no stop. First replace the KEM shared
secret by uniform; protected state during provisioning is not
externally copied, so no private KEM key is needed to simulate
any subsequently permitted disclosure. Next work down the h
internal target-path vertices. At each step replace the PRG
output under the now uniform hidden parent by two uniform
seeds. The other, off-path child is a simulation seed for that
entire subtree, giving *every* other leaf/key in it; the hidden
child continues the hybrid. The PRG replacement challenge needs
the split pair but never the hidden parent seed. After h such
steps, replace the leaf expansion under the final uniform hidden
seed by independent uniform (P,A). Thus every allowed
post-puncture snapshot is simulatable from the off-path sibling
seeds, and the entire non-target subtree data can be given to
the adversary without weakening this hybrid. This uses
e_K+(h+1)e_G per such device. At each hybrid before target
puncture an internal state representation may differ at hidden
points, but external exact same batching/replay/erasure projection
can use only the retained sibling seeds after the target leaf is gone.
This is not a simulation of a physically copied hidden ancestor.

For target confidentiality in the MAC variant, after replacing
every admitted target leaf output, all target M_d are independently
uniform even conditional on K; all A_d are independent of these
masks/keys. All public target tags depend on M_d and public fields,
not directly on K. Conditional on no target-key-dependent side
effects in the observable transcript, the two candidate worlds
are identical. Sum the above device hybrids in both candidate
worlds. With a fixed roster of u devices, the resulting
confidentiality bound is

    2u[e_K+(h+1)e_G] + 2 e_E + 2 e_correct.

With an adaptive roster from N provisionable endpoints, instead
use at most N such event-weighted terms. Concretely fix an order
of endpoint identities and only change the target wrap in a
device hybrid if that endpoint is admitted. The two neighboring
outer hybrids agree on runs excluding d; their difference is an
unnormalized probability restricted to the event of admission.
For this difference simulate the two neighboring outer games
with the other hybridized wraps sampled as prescribed and d
transitioning via the path hybrid above. Abort before any
forbidden target-ancestor exposure for d (that transcript cannot
contribute to the event under the admissibility definition,
even if roster selection was later). This costs N terms, not
a factor for exponentially many possible rosters. Do not claim
this bound when challenge slot or its setup context is also
chosen adaptively; for a finite fixed menu one can instead charge
the sum of target-template bounds. Counters/timing of receipt or
effect callbacks must be simulatable without K. If an implementation
returns key-dependent behavior during the protected game, the
stated simulation premise fails, rather than being fixed by a MAC.

For per-target endpoint authenticity, work in the pre-compromise
target-leaf hybrid just described. Replace the target tag PRF
by a random function using e_F. For at most q_v validation
attempts, the chance of correctly guessing a tau-bit tag on a
fresh input before the first success is at most q_v/2^tau.
Genuine exact authorized records aren't unauthorized effects;
consumption excludes re-admission independent of the tag.
For this fixed endpoint/slot the bound is
e_E+e_correct+e_K+(h+1)e_G+e_F+q_v/2^tau under a trusted
binding/clock and durable consume. For a multi-target attack,
apply an appropriate sum over tested target templates; the
single-target number is not a whole-fleet error guarantee.
In privacy, unauthorized validation need not be observable
except through public ideal validity/receipt semantics; if
a concrete extension instead exposes key-dependent output
*upon* new malicious acceptance, abort there and add the
corresponding whole-experiment authenticity error in each world.
Neither contraction nor physical policy rollback follows solely
from the secure PRG.

## 4. Two independent impossibility boundaries

**No retroactive revocation / weakest endpoint.** If target K is ever
available to an authorized endpoint, its arbitrary retained copy
cannot be withdrawn by any revocation message. If at least one
target participant still legitimately has the state required to
derive K from the observed released transcript, the historical
forward-secrecy condition cannot hold against that participant's
full snapshot at that time. Correctness supplies the recovery
algorithm. Accordingly an erasure acknowledgment offered by this
design is trusted reporting, not a cryptographic proof of physical
erasure, and the latest endpoint erasure matters for a common key.

**Exact refresh-cadence lower bound in a cloneable receiver model.**
Fix one endpoint that continues to be served for T activations,
with no cancellation used to avoid this availability commitment.
Assume a full copy of the endpoint's state can be obtained just
after any private refresh finishes and before the next activation.
Consider any stretch with no genuinely new private input to that
endpoint unknown to the observer (and no new isolated hardware
capability). Public transcript and even future public beacons are
allowed. Correctness implies the observer holding a clone can
perform the legitimate receiver's subsequent recovery from
that state, using identical public inputs and its own simulated
receiver randomness. The model requires key recovery to be
reproducible from cloned state and the public transcript. Private
receiver randomness correlated with a later recovery and unavailable
from these inputs counts as new private input, even if some of its
protocol messages are public. In this restricted cloneability model, a
post-compromise exposure bound of at most B subsequent activation
keys forces every such stretch to contain at most B activations.
Including initial establishment, serving T activations requires
at least ceiling(T/B) fresh private installations, i.e. at least ceiling(T/B)−1
subsequent refreshes after the initial establishment (T≥1, B≥1).
A single adversarial observation, exercisable immediately after
any one chosen installation, is enough for the lower bound.
This talks
about private refreshes, not whether the source is a KEM,
private physical channel or trusted hardware: it is not a lower
bound on cryptographic operations in unrelated models.

The batch design meets this cadence for B-slot independent roots
with guaranteed service. For a non-power-of-two B use the next
larger binary tree and never authorize the redundant tail.
At a fresh batch boundary, stop issuing delayed old-batch
activations if claiming recovery for all new activations. Exact
same-batch snapshots before erasure remain out of the prior-key
privacy theorem. A fresh one-use endpoint KEM is one possible
correct refresh only if its dk is never disclosed by the older
snapshot and trusted identities/policy remain sound; preloading
its decryptable secret into a clone does not heal. There is no
claim of PCS after continuing compromise or against a colluding
admitted device. The lower bound formalizes the bandwidth versus
refresh-from-compromise tradeoff; it isn't an MLS speed claim.

## 5. Exact operation and byte counts in the modeled baseline

A full w=2^h distinct consumption stream at one device expands
at most w−1 internal nodes on each side; one new leaf costs at
most h tree splits, plus one leaf split. Let S be consumed
slots. If p(S) counts their distinct internal ancestors, the
remaining frontier holds 1+p(S)−|S| seeds. Each expanded
internal node adds one live subtree, and each retired leaf
removes one. At depth d, p uses at most min(2^d,|S|) nodes;
bit-reversed leaf order attains this at all levels. Thus peak
secret frontier is exactly w/2 seeds for w≥2 (w=1 needs one
before consumption), minimal within the dyadic subtree-seed
representation after choosing maximal disjoint subtrees.
It is not a general private-storage lower bound. Indexed
metadata, incomplete-release caches and physical erasure
work are excluded.

Like-for-like **signed-release** baseline: per slot/device
one *independent ephemeral* conventional ML-KEM keypair and
capsule, authenticating all the ephemeral public keys for
one device in a single signed immutable manifest. Controller
posts one signed release per slot for all eligible recipients,
binding its capsules and per-recipient 32-byte masks. Compare
with the batched signed-release variant which preserves public
auditable signature authentication of each slot. We count
unique posted corpus fields, not sends or link-layer
duplication. The baseline does not waste a device signature per
slot and both designs can pre-distribute public keys. Both
may precompute KEMs if the result remains secret until policy
activation; only the batch model eliminates per-slot ephemeral
KEM work *altogether*. If fresh baseline roots are installed
just in time per slot, its potential compromise recovery can
be narrower; if prestaged in readable memory, its risk differs.

For N=16 devices, w=64 slots, all devices active and ML-KEM-768
(1,184 B pk, 1,088 B c, 2,400 B encoded dk, 32 B shared secret)
and ML-DSA-65 (3,309 B signature), the exact field counts are:

                                 fresh signed   batch signed   batch MAC
    KEM keypairs/encapsulations    1,024          16             16
    Public pk + c + mask bytes     2,359,296      69,120         69,120
    MAC tag bytes (32 per)                 0           0         32,768
    Total signature count                 80          96             32
    Raw total incl signatures      2,624,016     386,784        207,776

Baseline signatures are 16 device manifests and 64 controller
release records. Batched signed adds 16 authenticated bootstrap
responses; batch MAC replaces 64 release signatures by per-device
tags rather than claiming public verifiability. Each target
device's operational tree uses at most 32 seeds (1,024 B raw)
after bootstrapping, not counting scope metadata, active K, or
clock state. The independent pre-generated baseline could hold
64 encoded KEM secret keys per device (153,600 B); compact
KEM seed storage and just-in-time generation can reduce that
physical figure, so this is not the best possible baseline
state. These are byte/keypair estimates, not measured latency,
throughput, NIST approval or comparative security level.

## Primary comparisons

* [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final),
  [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final),
  [SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final).
  Consume each ephemeral KEM keypair once rather than invoking
  the KEM repeatedly with an ephemeral key. KMAC is standardized
  as a key-derivation PRF in final
  [SP 800-108r1](https://csrc.nist.gov/pubs/sp/800/108/r1/upd1/final);
  this analysis requires independent-label seed expansion and
  leaf PRF assumptions, not approval of the entire application
  protocol or a concrete advantage number for KMAC.
* [MLS RFC 9420](https://www.rfc-editor.org/rfc/rfc9420.html) uses
  group commits, epoch sequencing, and maintained ratchet trees
  for broader decentralized membership/evolving key security.
  Historical forward secrecy likewise depends on deleting old
  state. Its tree scaling, protocol features and assumptions
  make it an unlike-for-like byte baseline here. Its post-quantum
algorithm choices are described in the active [IETF PQ MLS
ciphersuite Internet-Draft -08](https://datatracker.ietf.org/doc/html/draft-ietf-mls-pq-ciphersuites-08)
(18 Nov 2026), not a final RFC at this checkpoint.
[Keep the Dirt: Tainted TreeKEM, Adaptively and Actively](https://eprint.iacr.org/2019/1489)
analyzes adaptive/active continuous group key agreement with a
different cryptographic attack surface. This construction instead
trusts a central linearizable authorizer, does not offer group-member
commits or concurrent decentralized updates, and measures a fresh,
independent per-slot/per-device KEM baseline under that same trust.
* [PQXDH](https://signal.org/docs/specifications/pqxdh/) uses
  signed ephemeral KEM key packages and provides PQ secrecy with
  differently scoped authentication; [ML-KEM Braid](https://signal.org/docs/specifications/mlkembraid/)
  is a sparse continuous two-party key agreement, with stronger
  asynchronous/post-compromise modeling than the chosen static
  refresh-cadence game. [TLS 1.3](https://www.rfc-editor.org/rfc/rfc8446.html)
  has established PSK amortization and disclaims full forward
  secrecy for 0-RTT, not per-slot subgroup distribution.
* [Green–Miers](https://isi.jhu.edu/~mgreen/forward_sec.pdf) and
  [Sahai–Waters](https://epubs.siam.org/doi/abs/10.1137/15M1030108)
  are primary puncturing precedents. The binary PRF tree and
  choice to use symmetric subsequent derivations are prior.
  The exact centered revocation-release game, scoped adaptive
  bound and quantitative tradeoff are evaluated here; publication
  priority is unresolved. No new primitive or increased hardness.

The security proofs and impossibility models are written. Lean
checks elementary cadence/byte arithmetic, not cryptographic
assumptions, and Python exhaustively checks small schedules and
the dyadic frontier; no live network or target is exercised.
