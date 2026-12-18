# Zero body-wrap rows by a shared puncturable tree
## Scope and counted comparison

One trusted sender; fixed authenticated roster of R≥1 honest provisioned recipients;
fixed finite catalogue of M≥1 public body identifiers with equal access roster.
Each identifier denotes just one application body. Separate objects, different
audiences, different recipient-private payloads or principals' private
credentials are not aliases. Catalogue identifiers map injectively to a public
binary tree's leaves, terminal keys are used exclusively as one-body AEAD keys,
and all context encodings are canonical and injective. A real implementation
is not supplied.

Each recipient can independently retire any subset of its catalogue and keeps
the canonical maximal subtree cover of its own live set. The trusted raw-state
snapshot interface sees that recipient's quiescent frontier seeds and labels,
not transient processing or erased copies, startup keys or sender storage.
There may be any number of adaptive snapshots of any recipients, archived
forever. Retirement has atomic erasure, no rollback, and no re-onboarding under
the same roster/catalogue epoch; those are ideal hardware/lifecycle conditions,
not guarantees supplied by a KEM. All setup and genuine successful decryptions
run behind the prior typed/linearizable release interface, with an Open
publishing plaintext only. A target already released at the irreversible
publication boundary is ineligible even if the recipient delays its read.

The matched prior construction uses one independent KEM-established tree root
per recipient, wraps a common DEK in one public 32-byte mask per recipient/body,
and encrypts each body once. This paper retains recipient-local retirement,
eligible challenge sets and one public AEAD body, not the stronger property
"recipient tree roots are statistically independent." Shared seed identity is
deliberate: don't reuse it across rosters/epochs/catalogues or use it for
individual authentication. No gain against schemes that already use such a
shared tree is claimed.

## Construction, admissibility and accounting

In one clean establishment the sender independently encapsulates once to each
registered honest ML-KEM-768 public key, obtaining K_i and ct_i. Take S=K_0
as catalogue tree root, and publish R−1 setup words W_i=S XOR K_i for i>0.
A recipient locally recovers S via its KEM, then the corresponding setup word
(except recipient 0). Authenticate the complete typed enrollment and bind
sender, recipient identities, registered keys, roster, tree/epoch identifiers,
ciphertexts and wrap indices. Require matching authenticated enrollment,
erase all native decapsulation keys/setup pads and temporary copies, and
forbid restoring an authentic enrollment after the clean window. Sender
storage is excluded by the same matched capture model; sender must generate
future bodies using S or an excluded sender state with equivalent capability.

Expand each internal seed by a QPT-secure keyed function with two disjoint
typed labels for ordered children (both distinct from all other uses).
Every body uses its leaf seed directly as its AEAD key; its nonce is unique
per body under the enrolled epoch even if two leaf seeds happen to coincide.
Authenticate the exact body metadata and ciphertext, binding that enrollment
and canonical object/body identity; authenticated associated data includes
epoch, roster and body identity. There are no body key-wrap words and no
native decapsulation after clean enrollment. Untrusted replay cannot install
seeds or bypass a local retirement: accept only the exact current catalogue
record, and run the prior typed retirement and Open gates. Neither XOR nor
AEAD supplies the sender's roster/manifest authentication by itself. One can
state the result with an ideal exact authenticated manifest, or add a
separate quantum authentication/binding reduction for accepted changes.

For any recipient frontier the union of covered leaves is exactly its live
set. For an archived set of snapshots the covered keys are exactly the union
of those live sets in the *symbolic graph*: a label is reached iff an archived
cover contains that leaf. Cryptography proves computational confidentiality
for eligible other labels; it does not give an unconditional "cannot guess
a key" claim. Independent retirement is local, not global. One alternate
recipient captured while its leaf is still live, or a same-body authorized
plaintext Open through any other route, disqualifies the entire body.
Retiring later does not erase copies held by a recipient or the adversary.
Conversely a still-live trusted alternate is harmless unless captured or
opened. The challenge eligibility predicate is the same as the independent
trees/correlated immutable masks construction, which also decrypts the same
body through any live row.

At M=512,R=8, with 1088 B/capsule and 32 B/word, enrollment+key transport
counts are 8·1088+7·32=8,928 B versus 8·1088+8·512·32=139,776 B.
Exactly 130,848 B of counted fields are removed (~93.61%). Same application
body field, AEAD operations, and enrollment capsule counts. Public-key
transport (if needed), catalogue/epoch descriptors, signatures, validation,
trust, external rollback anchoring, transient copies, and traffic framing
are excluded; if authentication attaches per-word overhead the actual
difference depends on representation. No claim of standardized composition,
runtime speed, reduced ML-KEM size, or "stronger than ML-KEM."
This is a provisioning/storage comparison, not a public-key encryption
service for new senders, a multiple-audience scheme, or post-compromise healing.

## Adaptive transcript proof, conditional on primitive assumptions

Use classical API messages (including adaptively chosen snapshot, retirement,
enrollment-manifest replay, and Open requests), allowing arbitrary QPT local
computation. At a single target's first creation receive two same-length
messages and publish one encrypted under hidden challenge bit b. Other
honest bodies' plaintexts are simulatable and can themselves be chosen by the
adversary. No challenge plaintext is otherwise disclosed by sender or storage
outside the declared interface. Score with fresh fair coin on invalid runs;
not a conditional-on-success claim. No query may directly test/obtain a
secret from malformed/unregistered ciphertext. Secret-dependent failures,
length leaks, debugging interfaces, and mid-operation captures are out of
scope. Replay of authorized prior results is ordinary historical leakage
and counts as a committed Open. Exact body identity is necessary. No coherent
oracle queries are covered even if the PRF assumed is secure with coherent
oracle access.

For a fixed world b:

1. Idealize authentication/current-record checks, charging separately any
   probability of a successful forgery/binding failure and enrollment errors.
   In the resulting game every eligible setup is an authenticated genuine
   sender record. Hybrid each of the R honestly generated KEM secrets to
   independent uniform bits as given in the single-key IND KEM challenge
   (even passive one-capsule suffices here). The reduction gets the candidate
   bitstring and can use it consistently for simulated sender/receiver
   derivation; it never needs to answer native Decap, use the unknown native
   secret key, or emulate transient setup traces. Bound setup mismatches
   separately in real endpoints. Each recipient's keypair independently
   generated; challenge switches across recipients, not post-exposure keys.
   Now W is uniform and independent of S, so generate W independently.
   These setup hybrids could be run before guessing target; alternatively
   guessing first gives the conservative bound below.
2. Fix a guessed catalogue ID j before the run. Fair-abort on a different
   target, or as soon as any accepted snapshot would reveal an ancestor
   (including the leaf) of j or any accepted release would reveal its
   plaintext. The gain in signed score over fair scoring is exactly 1/M
   of that in the named game, irrespective of how branches are chosen
   adaptively: average over guesses, for each valid run just one guess
   counts, and prematurely aborted branches would have contributed no
   non-fair score. Eligibility and the abort guard depend on public labels,
   external actions and past releases rather than the secret bytes.
3. Replace only the two returned children at each strict ancestor of j,
   going root-first. At each switching point the current path seed is uniform
   and independent of all previously sampled sibling seeds and setup W. Use
   the unknown uniformly keyed QPRF challenge for its two typed outputs;
   if a path-seed snapshot would occur, terminate before supplying it, with
   fair score. Other child/subtree keys are computed from returned strings,
   and key dependencies are re-used exactly for repeated snapshots and
   stateless Open checks. Prior switched path nodes are still not revealed;
   enumeration of cover labels suffices to detect every revealing action.
   Off-path coincident byte keys need not be conditioned away; the real PRF
   game permits locally evaluating at known seeds (even an accidental
   coincidence), and the switching advantage already accounts for that
   additional correlation. No raw byte equality controls eligibility.
4. The target leaf is now an independent uniform hidden AEAD key, separated
   from all side keys and metadata. Embed one nonce-respecting AEAD
   left/right challenge, sign its returned ciphertext if appropriate, and
   do not invoke target decryption. A valid target record is genuine and
   decrypts correctly, so a request which would return it is fair-aborted
   without needing the unknown key. Replay of other exact body records is
   simulatable. All declared illicit or retired requests fail before trying
   a key. We do not reduce chosen *unauthenticated* AEAD or native KEM
   decryptions, chosen-key registration, active setup exposure, or past
   recipient plaintext knowledge to this theorem.

In distinguishing-gap convention, with per-game authentication/error bound
epsilon_auth+corr and maximum depth h, a conservative bound is
2(epsilon_auth+corr + R epsilon_K) + M(2h epsilon_P + epsilon_A), where K
is the single-capsule KEM gap, P the single-key QPRF gap for the above
switching algorithms, and A the AEAD left/right gap. To see the setup
position: perform authentication and KEM changes for each entire b world
first, without guess; then apply 1/M fair-score simulation to the all-ideal
KEM worlds, do h path switches in each world, and compare their final AEAD
worlds. Stateless sender/body buffering and authorized live receiver states
are part of the game syntax; no claim beyond the specified interface. With
no captures and only trusted interfaces, still explicitly assume classical
API/QPT models of each cryptographic primitive, not an inference from a
FIPS publication alone.

## Exact provisioning information bound and scope

Let X_i be independent recipient private setup pads (or independent full
private side information), W all public setup data, and S any agreed shared
secret. Suppose H(S|W)=lambda and H(S|W,X_i)=0 for every i. All entropy
measured in bits, no other pre-shared private state/channel. Then exact
public entropy at least (R−1)lambda. Indeed with X=(X_i), independence gives
I(W;X) >= sum H(X_i|W) − H(X|W)=TC(X|W), since the difference is the
sum of each I(W;X_i). The deterministic decodings give
TC(X|W)=(R−1)lambda+TC(X|S,W) >= (R−1)lambda. Upper attains for R
independent lambda-bit uniform pads by S=X_0 and W_i=S XOR X_i; every
(S,W) tuple equiprobable. For mandated prechosen S independent of X,
also H(W|X)>=H(S|X)=lambda, so H(W)>=R lambda, attained by wrapping to
all R pads. Public lengths imply the entropy bound for fixed-length
messages; not a general computational/interactive bandwidth lower bound.

The same ideal lower bound applies to an M-key vector with joint entropy
M lambda *conditioned on all public key-routing data*, if recipient private
side information is still independent when introduced and each initially
recovers the vector. It does not count/reason about payload ciphertext as
perfectly key hiding. Nor does it prove a lower bound for computational
pseudorandom expansion, shared-state setup, or arbitrary protocols. It
explains exactly why moving roster correlation into a one-word initial
seed and deriving application keys computationally avoids old independent
fresh-DEK row accounting. A requirement that recipient-specific secret
keys be unlinkable even on the shared live body is genuinely stronger:
two recipients who can recover the identical DEK or plaintext cannot
provide independent secrecy of that shared value. Splitting audiences or
recipient-specific objects can avoid that aliasing but changes the model.

## Primary comparison / reading

* NIST FIPS 203, Table 3 and §3.2–3.3: standard ML-KEM sizes and shared
  secret, and safeguards for equivalent seeds:
  https://doi.org/10.6028/NIST.FIPS.203
* NIST SP 800-227, September 2025: application and key-establishment
  boundary; this construction is not claimed as approved:
  https://doi.org/10.6028/NIST.SP.800-227
* Green–Miers, IEEE S&P 2015, Forward Secure Asynchronous Messaging from
  Puncturable Encryption: long-known use of puncturing for asynchronous
  forward security; no priority claim for shared-tree puncturing:
  https://doi.org/10.1109/SP.2015.26
