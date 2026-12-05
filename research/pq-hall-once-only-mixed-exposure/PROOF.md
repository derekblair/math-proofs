# Stale-private post-quantum envelopes with a once-only authorization cut

## 1. Separate statements

We prove a multi-alias mixed-disclosure hybrid for one data-encryption
key, and a scoped authorization certificate with an impossibility if
its witness state is co-compromised with the Hall state. A PQ KEM
does not authorize decryption. A certificate does not protect
plaintext delivered to a compromised destination.

A scope is a stable tenant, record-version and action identifier.
An alias is an independently provisioned transport and Hall release
attempt for that same scope. A fresh alias never creates a new scope.
The challenge plaintext is not delivered to the tested adversary;
public outcomes may not reveal it or an internal cross-factor
consistency check.

## 2. Construction and assumptions

Use a fresh uniform bitstring K for one AEAD payload ciphertext, with
a nonce used once under K and canonical record metadata as associated
data. For each alias a introduce independent fresh masks:

* T_a is the output key of an assumed robust PQ transport KEM, with
  the exact suite, recipient keys, both component encapsulations and
  transcript/domain binding public.
* H_a is uniform of the same length, shared by the original 14- or
  44-word Hall scheme with its declared protected stale family.
  Use an exact bitstring representation, e.g. sufficiently many
  characteristic-two field lanes, not biased truncation.
* Publish X_a = K xor T_a xor H_a. A trusted issuer authenticates a
  canonical exact descriptor including X_a, the signed payload object
  or collision-resistant binding, scope/record version, alias/attempt,
  recipient and collector identities, and full transport context.
  Provisioning, witness and release receipt tags are distinct. XOR
  is not an authentication mechanism for an untrusted string.

A QPT adversary uses classical request, exposure and oracle interfaces.
For each challenge alias it may adaptively see protected Hall trustee
states or functions of them, and eventually either fully obtain T_a
while keeping H_a within the protected family or fully obtain H_a
while keeping T_a protected. It may use neither branch. Its choices
can be adaptive and differ across aliases. All partial Hall exposures
are counted in their lifetime union in the downward-closed family,
not merely per request. An out-of-promise Hall view is treated as a
full Hall disclosure or is excluded; labels cannot make it private.
A recipient may use both masks internally but may not give the
adversary the plaintext, validated key, payload-dependent effects,
or a decrypt-and-report-validity oracle for the test object. Public
decisions must be simulatable from the allowed data.

Assume the robust transport security game allows replacing T_a with
an independent uniform key when T_a is not fully exposed, even given
public transcripts, allowed bad-constituent information, and classical
nonchallenge queries. At least one constituent must provide the
relevant QPT security, and the combiner must preserve it in the chosen
model. For example assume a full-transcript robust split-key PRF
combiner with independently generated keys and a proof in the
classical-oracle QPT model. A classical combiner proof alone is not a
QPT proof. Exposure of the exact mask is distinct from compromise of
a reused recipient private key. Full per-alias private-key exposure
is allowed only with independently provisioned credentials or an
explicitly justified auxiliary-security property. Authenticate
recipient-key enrollment. The model does not prove a new combiner.

For at most N adaptively instantiated challenge aliases, the
payload left/right advantage is bounded by

    Adv_AEAD + sum_{a=1}^N Adv_transport,a + Adv_scope_auth.

The authentication term accounts for assumed multi-user QPT
unforgeability/binding failure. The transport terms are absolute
distinguishing differences, whereas the payload advantage is
success-minus-half; the transport reduction samples the payload bit
and emits an indicator of the adversary guessing correctly.

## 3. Adaptive mixed-disclosure hybrid

Replace the public X_a by independent uniform strings one alias at
a time. Each transport hybrid knows K, signs its simulated
descriptors and consistently simulates the other aliases. Partition
the tested success probability according to whether H_a was ever
fully obtained. An alias which is never instantiated is vacuous.

**No full H_a.** For any fixed classical transcript of trustee
requests with allowed exposure union, the relevant share-value
distribution is exactly independent of H_a. At a permitted prefix
the conditional distribution of another still-permitted reply is
the ratio of two such probabilities (where the denominator is
positive), so it is independent of H_a. Given K, T_a and X_a the
real H_a is determined, but that does not change these admissible
distributions. Couple the genuine and uniform-wrap experiments on
all such prefixes, stopping immediately before delivering a full Hall
disclosure. Whether the adversary chooses that request depends only
on the coupled prefix. Full T_a exposure is allowed in this branch:
the undisclosed uniform H_a makes X_a uniform independently of T_a.
QPT computation between classical queries does not change equality
of the corresponding quantum state transitions by classical prefix.

**Full H_a ever obtained.** Use a target transport challenge T* and
publish X_a = K xor T* xor H_a. Honestly provision H_a and answer
when it is fully revealed. Abort with Boolean 0 on any full T_a
exposure (or excluded transport query), since such histories never
count in this branch. Output 1 iff H_a was revealed and the
adversary guessed correctly. With genuine T* the counted branch
has its real distribution. With uniform independent T*, X_a is
uniform independently of K, H_a and the public transport transcript;
the branch has the uniform-wrap distribution. External effects
requiring both factors and not simulated by the permitted view
remain out of scope. In particular, a public consistency result
could distinguish a simulated wrap regardless of the KEM.

So each replacement costs at most one transport reduction, with no
guessed branch loss or exponential guess of the cross-alias exposure
pattern. After all replacements, independent X_a and permitted mask
exposures can be simulated without K; invoke the AEAD challenge.
Only classical request/reply interfaces are considered.

**Reuse obstruction.** Both masks of one alias immediately determine
K. Even if every alias individually discloses at most one named
mask, reused H across aliases a and b makes T_a plus H_b sufficient
for K, and reused T makes H_a plus T_b sufficient. The robust
combiner is inside T_a. Bare XOR of two KEM outputs without
transcript binding is not claimed robust. The mathematical
confidentiality statement applies only when its exposure and
observable-output assumptions are respected; the witnesses alone
do not enforce these assumptions.

## 4. Once-only authorization and co-compromise obstruction

Put seven authorization witnesses on a seven-rook placement with
their signature keys and persistent, atomic local scope locks
isolated from the stale Hall state. They verify authentic consent
for the exact immutable scope, alias, attempt, record, action and
collector. An honest witness commits the stable scope to the first
valid tuple it signs, rejects conflicting tuples, and treats
same-tuple signing as idempotent. Rollback is excluded. The trusted
collector and Hall workers accept only five distinct signatures on
the same exact canonical tuple and do not give raw shares to the
broker. A valid cancellation can be an alternate terminal decision
under the same lock, not revocation after key/permit release.

Suppose at most one fault line plus one extra cell can impersonate
or withhold witnesses over a scope lifetime. The seven-rook placement
limits that active witness fault to two identities. Two size-five
quorums intersect in at least three, one honest, so no two distinct
tuples can both be certified. At least five honest witnesses
respond for one uncontended valid proposal with eventual delivery.
There is no promise of liveness under concurrency, consensus,
rollback, or post-claim split-vote recovery. This is conditional on
signature integrity and persistent non-equivocation.

Any pair of rook witnesses is an admissible active fault (use a line
for one and the extra cell for the other). For threshold t among w
under arbitrary b faults, safety and solo availability require
2t>w+b and t≤w−b, hence w≥3b+1; at w=7,b=2, t=5 is exact.
With ≤6 witnesses three size-≤2 faulty sets cover all witnesses,
ruling out any quorum family with those safety and solo availability
properties under arbitrary two faults.

**Co-compromise obstruction.** If a permitted Hall stale view also
gives complete witness impersonation on its cells, no same-grid
quorum family has both honest intersection and availability for
every allowed stale set. Partition the grid into three disjoint
parallel row blocks of sizes 3,3,2 (each is a permitted stale set
by using no more than four unacknowledged parallel lines). For any
placement, availability implies some quorum avoids the first
block and another avoids the second. Their intersection is
contained in the third block, which may equivocate. The remaining
honest subsets are disjoint and can locally commit different valid
tuples in the certificate model. A separate authorization state,
a narrower fault budget or weaker availability is essential here.
This is a quorum-family result, not an impossibility for all
distributed authorization mechanisms.

A certificate proves at most one distinct authorized tuple, not
exactly one external delivery. A nontransactional external sink can
perform an effect and lose the acknowledgment, or miss the effect
entirely before a crash; the resulting recovered local state can
be identical. Retrying may duplicate the former and not retrying
may omit the latter. An idempotent destination or atomic
coordination is a separate requirement. This is not plaintext recall.

## 5. Literature and verification

[ML-KEM, FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) is
standardized. NIST [selected HQC for standardization](https://csrc.nist.gov/News/2025/hqc-announced-as-a-4th-round-selection);
we assume a specified reviewed version and do not assume finalized
HQC FIPS. [Giacon–Heuer–Poettering](https://eprint.iacr.org/2018/024)
give the split-key robustness framework. [The Best of Both KEMs](https://eprint.iacr.org/2025/1444)
studies when ciphertext omission inside the combiner is justified;
this envelope does not use that omission.
[Malkhi–Reiter](https://users.ece.cmu.edu/~reiter/papers/1998/DC.pdf)
give the Byzantine quorum baseline. [Saltzer–Reed–Clark](https://web.stanford.edu/class/archive/cs/cs240/cs240.1044/readings/endtoend.pdf)
give the end-to-end duplicate-suppression baseline. The scope of
this work is mixed exposure across aliases and the concrete
co-compromise obstruction, not priority, a new primitive,
certification, deployment, or live system analysis.

Witness.lean checks the generic three-cover obstruction, row
partition and threshold supply/intersection arithmetic. The
cryptographic game argument and primitive premises are written,
not formalized. Python controls cover finite toy mixed-disclosure
transcripts and witness certificates, not ML-KEM, HQC or live
protocols. LEAN.log is expected output recovered from the prior
Lean 4.27.0 cold replay; the current reset environment has no Lean
binary and must not be described as having independently rerun it.
