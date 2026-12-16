# Exact distributed revocation cut and rate for pre-staged agent envelopes

## Result and threat model

Consider a single live envelope attempt, with an identifier binding the
recipient device and its enrollment epoch, immutable object/version,
purpose, trusted policy identifier, key-capsule context, and a fresh
attempt nonce. There are n independently scoped custodians. A valid grant
can be recovered from g distinct raw shares. An authoritative revoke
completes for this attempt at a barrier with r distinct authenticated
erasure acknowledgments. Each honest ACK is atomic with a durable
tombstone inhibiting any later old-attempt emission, and with destruction
of the stored share and its genuinely recoverable descendants. It need
not invalidate a previously emitted share already committed to send,
even if that packet has not arrived yet. Races may have arbitrary delivery
order; an agent can delay, repeat and reorder all classical requests.
The collector, agent, and target receiving device may be adversarial.

At most f distinct trustee share sources over the whole attempt lifetime
are Byzantine or exposed, chosen adaptively; recovering a trustee's
archived provisioning ciphertext with a subsequently exposed key counts
toward f. This is not a simultaneous-fault or mobile-per-round budget.
At most s *honest* shares of the target attempt have already become
externally recoverable before the acknowledgment cut, counting irrevocable
dispatch, not receipt. Assume f+s<g for the exact pending-at-cut result.
This is a premise about pre-staging/exposure, not something enforced by
a threshold itself. Authorized activity for a different object or a
different independently set-up attempt does not spend s. Once an exact
object key is legitimately disclosed outside the adversary exclusion
boundary, it cannot be withdrawn. There is no guarantee of hiding it
from an authorized recipient who exports it.

In this distributed model the ordinary protected atomic controller in
the earlier one-KEM-per-device batch is not assumed. Each honest trustee
instead has local atomic state. There is no consensus assumption,
real-time ordering of grants with respect to all revokes, or bounded
network latency. This is a sharp pending-at-barrier promise within a
specified raw-release and erasure model.

## Tight speculative cut

A grant collection G of size g and an ACK set A of size r have at least
t = max(0,g+r−n) common identities. Each common identity capable of
contributing to G after the cut must either be an exposed trustee or
have already emitted an honest share before the cut. There are at most
f+s such identities. Therefore the grant is impossible whenever

    g+r > n+f+s.                                        (1)

Conversely, suppose g+r≤n+f+s and f+s<g, with 1≤g,r≤n. Choose A and G
with the minimum intersection t (take an initial r block and final g
block). Choose f compromised nodes inside G, first taking as many of
A∩G as possible. Each of the remaining max(0,t−f) honest intersection
sources emits before ACK; this number is at most s. Give the adversary
the f exposed shares as well. The attempt is genuinely pending at the
cut because f+max(0,t−f)≤f+s<g. Close every remaining honest ACK holder
without emission. Delay the revoke notice for the honest nodes of G
outside A; they receive the old authorization and emit after the barrier.
There is at least one such node still needed, and all g shares are now
recoverable. This is a schedule in the symbolic model, not a procedure
for targeting any system. Thus (1) is necessary and sufficient for every
admissible schedule in this family, and the exact potentially exposed
share count is min(n,n−r+f+s).

If either grant or revoke should be able to finish when the other
operation does not contend and any f trustees are permanently silent,
both thresholds must be ≤ n−f. For a larger threshold f silent trustees
could block progress; for a permissible threshold assume the remaining
honest trustees are willing in the indicated solo operation and their
messages eventually arrive. Condition (1) has a feasible threshold
pair iff n≥3f+s+1. For s=0 this is the standard Byzantine intersection
size. Each additionally coverable speculative emission consumes one
unit of this resilience budget.

If "still pending" means *every* partially emitted attempt with less
than g total recoverable shares, the natural worst case is
s=g−f−1, i.e. the adversary already has f shares plus all but one
other share needed. Substitute in (1): r must equal n.
Any nonzero silent-fault tolerance is incompatible with that guarantee
in this raw-collector class, even though a standard quorum intersection
might contain honest nodes. Signing an ordinary erasure ACK, waiting
for replay protection, and choosing larger q do not recall shares
already out of the honest trust boundary. The conclusion is not an
impossibility for consensus-based atomic release, protected pre-vote
protocols with no recoverable shares, or different reveal semantics.

### Data-dependent certificate, without assuming a counter of s

An honest trustee issues a scoped negative acknowledgment only if it
has *never* made its share externally recoverable and has made future
emission impossible. Implement the local control so emission is durably
marked before it could irrevocably dispatch. A conservative false
positive emission mark reduces liveness; a false negative breaks the
security premise. Markers and ACKs contain no function of the share
value. An honest positive ACK may still record an erasure, but does not
certify the share absent from circulation.

With z different authenticated negative ACKs, at least z−f distinct
sources are permanently unavailable. The exact worst-case condition
based on this evidence alone is

    z ≥ n+f−g+1.                                        (2)

For necessity choose up to f of the negative ACKs from exposed sources
and allow all nonnegative identities to have already emitted or to
become eligible to emit; otherwise there is no guaranteed absence.
For heterogeneous fault classes, the same argument says every grant
set must hit the negative-ACK set outside every fault set allowed by the
threat model. Duplicate or replayed ACKs by one identity count once.
For ramp privacy below, use g=p+1 in (2) when asking for zero leakage,
not g equal to the full reconstruction threshold.

## Integrating a device-locked capsule and an optimal raw-share rate

Prepare a random attempt-specific one-time mask R independently of the
uniform lambda-bit object key K. Compute U = enc(K) XOR R, where enc
pads K if needed. Publish a device-encrypted capsule of U before the
final grant. Use a distinct authenticated recipient device identity and
ephemeral public key, with scoped standard KEM-DEM (e.g. a protocol
using NIST ML-KEM plus a suitable nonce-respecting AEAD) and authenticated
nonconfusable fields. Encrypt the body separately once using K.
The dealer, not the requesting agent, authenticates share and capsule
contexts; do not publish which hidden share value is correct via a
public deterministic key check, signature on an unrevealed share, or
dictionary-testable hash of that share. A dealer receipt authenticating
a share can be carried privately with that share and revealed with it.
No adversary-triggered arbitrary decryption API is assumed. Everything
below uses independent masks for different attempt identifiers and
does not combine a previous fragment with a new ticket.

For the policy layer it is safe to give the adversary U in the clear
for the selected canceled attempt, stronger than a full recipient
key leakage. Secret-share R among trustees over a finite field, with
perfect privacy up through p slices and exact recovery from g>p
slices. The widest admissible zero-leakage cut at fixed n,r,f,s needs

    a = n−r+f+s,     p ≥ a,     g > p.

For any specific set of a identities, the minimum-intersection
counter-schedule above generalizes to make precisely those identities
recoverable after the cut: make its complement the undeniably sealed
part, choose f exposed sources and s already emitted within the ACK
portion, then delay the non-ACK ones. Under the feasible regime a<g≤n
one has r>f+s, so these set sizes exist. Consequently one needs perfect
privacy for every subset of size a in this symmetric model, not just
a common distribution over stale shares. If a>p, the transition to a
ramp scheme would generally leak *part* of the mask even if it did not
permit full recovery; don't conflate these thresholds.

**Lower bound.** For a perfectly private up-to-p/recovery-from-g
sharing of a lambda-bit uniform secret, fix g sources, and select any
p among them. The first p reveal zero information. The remaining
g−p must resolve all lambda bits, so their joint conditional entropy
is at least lambda. If each raw share is at most b fixed bits, then
(g−p)b≥lambda. The proof also holds with public setup side data
conditioned on when the secret retains lambda bits conditioned on it.
This lower bound does not cover protocols transmitting correlated
side data, changing share encodings at grant, or privately aggregating
output at a protected combiner.

**Construction.** Let the field be GF(2^b), with enough distinct nonzero
evaluation points for all n trustees. The high g−p coefficients of
a degree <g polynomial are the mask symbols and the first p
coefficients are independent uniform random field coefficients.
For any t≤p distinct points the matrix of the first t coefficients
has full Vandermonde rank, so their t evaluations are uniform
independently of the full mask. Any g distinct evaluations uniquely
interpolate the mask. Use b≥ceil(lambda/(g−p)) and, if needed,
randomly pad the mask to (g−p)b bits and use enc(K) of that length.
No coding of a real system or threshold KEM is proposed.
This is ordinary polynomial ramp sharing, not a new secret-sharing
primitive or a claim of strong ramp secrecy above threshold p.

At thresholds with solo availability (g,r≤n−f), the useful width
g−p is bounded above by n−3f−s. Taking g=r=n−f and p=2f+s
attains it; the optimal raw share width is at least
lambda/(n−3f−s), achievable up to the necessary field size and integer
rounding in the stated field construction. For n=16,f=2,s=1:
g=r=14,p=5, gap 9. For 256-bit K, use nine 29-bit symbols
(261 mask bits, five pad bits). The raw grant output is 14×29=406 bits.
An exact integer enumeration checks 406 is the minimum total raw
g·b under all admissible uniform-width g,r for this example.
A full-mask threshold with perfect secrecy until immediately before
reconstruction needs b≥256; even optimizing g gives minimum
g=2f+s+1=6 at r=14 and 1,536 total raw bits, whereas using g=14
would cost 3,584 bits. These are partial raw-share bit budgets only.
They omit KEM ciphertext, body encryption, authentication, channel
framing, trustee provisioning and erasures. Ramp uses more responding
trustees (14 vs 6), so this is not a measured latency, energy, or
whole-system improvement.

## Exact confidentiality scope and replay assumptions

Work first with ideal private share delivery and honest monotonic
per-trustee state, but adaptive reveal, policy and trustee-exposure
queries with classical inputs/outputs from a QPT observer. Decisions
to disclose which share are driven by policy, authentication, local
state and the transcript, never by extra leakage from a secret
share's value. Exposure of a released share from an honest device
alone is permitted, no direct comparison to hidden shares or arbitrary
validation oracle. Randomness and fresh mask R are generated by
a trusted dealer, not supplied by the requesting agent. Auditing that
trust/erasure in an implementation is a separate question.

For a challenge attempt within the cut budget, at most p distinct
valid shares occur in its complete adverse transcript. Uniform
Vandermonde projections remain perfectly secret under adaptive
classical index choices: conditional on any realized prefix,
the next new evaluation when staying within p is uniform independent
of the mask and all already revealed values. Duplicate indices add no
randomness. This allows identical path-by-path transcripts for all
fixed object keys K even if U is public: choose U uniformly first,
then use fresh independent field symbols for up to p queried shares.
For each fixed K this has exactly the same joint distribution as
formation U=enc(K) XOR R and the ramp projections. Quantum side
registers produced by an observer using classical interface messages
have the same ensemble on these identical transcript distributions.
This is information-theoretic hiding of K from the capsule-and-share
layer, not information-theoretic plaintext confidentiality of AEAD.

In an IND-CPA body experiment on equal-length messages, the capsule
and gate transcript can thus be simulated without the challenge body
key even for adaptive requests on its visible public metadata.
Nonchallenge object keys and shares are independent; simulate those
normally. Then assume a suitable nonce-respecting AEAD has
computational privacy against the specified classical-interface QPT
observer. Standard KEM-DEM of the receiving device supplies an
independent device-confidentiality boundary for released attempts
whose decapsulation state is protected, not required for the ideal
canceled-capsule secrecy argument. A concrete trustee or device
transport must also be replaced by its standard authenticated quantum
secure channel game or counted as exposing its relevant secret if
there is no such assurance. We do not offer superiority over ML-KEM,
implement these transports, or prove a full protocol reduction for
any deployed cipher choice. One may use ephemeral per-device
keys with erasure of decapsulation, recovery and cached plaintext
secrets, but no cryptographic proof of erasure, active receipt
freshness, or adaptive forward secrecy for a released object is claimed.
If any alternative attempt exposing the same K from an authorized
recipient is accessible, it is excluded from this protected-key game.

Receipts must bind the exact attempt, device enrollment/key epoch,
purpose and ordered full context under an authenticated channel or
suitable signature; changing scope or replay across epochs cannot
create a valid release. A monotone tombstone acts before the ACK and
must not roll back across crashes, restores, backups or re-enrollment.
Replays of the same already published fragment are counted once and
cannot introduce a new distinct trustee input. The model does not
provide exactly-once external business effects after the key is
released, revoke a fully reconstructable target, undo plaintext copied
by an authorized recipient, or defend against an authority choosing
incorrect access rules. The cryptographic algebra presupposes that
trusted policy boundary.

## Primary comparison and reproducibility

- [Malkhi and Reiter, Byzantine Quorum Systems](https://users.ece.cmu.edu/~reiter/papers/1998/DC.pdf)
  gives authenticated quorum intersection against Byzantine participants.
  Our extra budget is honest shares that were already irrevocably emitted
  before acknowledging revocation; such an ACK does not certify absence.
- [Tang et al., FADE](https://www.cs.cuhk.hk/~cslui/PUBLICATION/tdsc12_tech.pdf)
  uses Shamir and a threshold erasure condition for assured deletion.
  This matches the no-prior-exposure, no-Byzantine version of the cut,
  while we separately count stocked fragments under adverse races and
  derive the matching raw ramp rate and negative evidence rule.
  [Vanish](https://www.usenix.org/legacy/events/sec09/tech/full_papers/sec09_crypto.pdf)
  likewise used threshold shared data keys and expiring distributed copies.
- [Yamamoto, threshold ramp sharing](https://onlinelibrary.wiley.com/doi/10.1002/ecja.4410690906)
  and [Iwamoto and Yamamoto](https://arxiv.org/abs/cs/0506065) describe
  ramp sharing and the distinction from strong secrecy in the intermediate
  range. The polynomial primitive is not new.
- [Zanzibar](https://www.usenix.org/system/files/atc19-pang.pdf) gives an
  externally consistent authorization service; our counts do not
  substitute for an externally consistent policy or a consensus service.
- [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final),
  [SP 800-227](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-227.pdf),
  [NIST FIPS 204](https://nvlpubs.nist.gov/nistpubs/fips/NIST.FIPS.204.pdf)
  and [RFC 5116](https://www.rfc-editor.org/rfc/rfc5116.html) define the
  relevant protocol components, not this composition. No concrete
  security level or priority is claimed.
- The prior centralized per-device batch arrangement in research PR #174
  releases masked keys via an assumed trusted atomic activation decision
  and preserves older slots with punctured device state. The current
  report neither repeats nor improves its KEM invocation count. It
  supplies a distributed release/erasure boundary when such a controller
  is deliberately not assumed.

RevokeCut.lean proves the finite-set cut, scalar tightness/boundary, and
ramp-width arithmetic (standard axioms only). The entropy and quantum
composition arguments above are written proofs, not Lean theorems.
verify.py independently enumerates exact role assignments and negative
evidence for n≤6, all coefficients and exposed point sets for a GF(7) toy
ramp, and exact bit budgets for the 16-trustee illustration. No network,
live policies, credentials, or actual cryptographic service are used.
