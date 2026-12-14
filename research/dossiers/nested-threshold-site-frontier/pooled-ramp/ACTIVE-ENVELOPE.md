# An active-ciphertext envelope for topology-aware pooled sharing

**Conditional written result.** The [160-capsule pooled ramp](RAMP.md)
can support a single-challenge public-key **chosen-ciphertext**
envelope under separately stated post-quantum primitive assumptions.
The original physical key disclosure policy and honest erasure
recovery are unchanged. This result is in a trusted-decoder model,
not Byzantine threshold decryption, not endpoint compromise
resilience beyond the specified key reads, not a new KEM, and not
an implementation or deployment recommendation.

The composition borrows the one-time verification-key labeling
idea from [Dodis–Katz, Chosen-Ciphertext Security of Multiple Encryption](https://cs.nyu.edu/~dodis/ps/2enc.pdf).
The contribution here is the adaptation to the fixed-coordinate
Moore witnesses and adaptive physical exposure, with the same
explicit topology survival factor. No priority claim for the
underlying signature transform.

## 1. Model and envelope

Take independent fixed endpoint KEM key pairs, authenticated
public roster/suite identifiers, a strongly unforgeable
one-time signature, and two domain-separated one-use AEAD
interfaces. One-use AEAD means at most one encryption per
independent key, with a canonical nonce; security includes
integrity under changed associated data. Key lengths and formats
are fixed by the suite. For the concrete field in the layout,
the uniform 32-byte encoding of a field element is the outer
AEAD key. Treat the field size and primitive parameters as
appropriate to the chosen security parameter in an asymptotic
formulation; the 256-bit accounting below is only an example.

Encryption chooses a fresh one-time signature key pair
(sk_sig,vk), an independent uniform field element S, and
the same ramp shares z_i of S as in RAMP.md. At each slot i:
1. Encapsulate to its fixed public key, obtaining native capsule
   C_i and wrapping key K_i.
2. Seal the 32-byte share z_i using K_i and label
   enc(suite, roster, i, vk). The label and canonical fixed
   nonce are public. The native capsule and sealed value are
   separate fields of the record.

Seal the user message with S under the outer AEAD, with a
separate purpose label and the same suite/roster/vk. Sign the
canonical full body once, including vk, all ordered native
capsules, all sealed values, and the outer ciphertext. The
signature and body are the sole canonical outer ciphertext
representation; equivalent serialization variants are rejected.

The trusted decoder verifies the full signature and canonical
syntax **before** opening any slot. It uses a public deterministic
selection and rank-reconstruction rule on available valid shares,
rejecting unsupported masks or insufficient rank, and returns
only the outer AEAD plaintext or generic failure. The decoder
does not expose timing, masks selected by validation, parsed
shares, raw keys, or diagnostic strings to the adversary.
An honest ciphertext still decrypts with one honest domain
outage plus six physical-site erasures by the original rank
argument. The decryption oracle can even take a caller-chosen
supported erasure mask as an explicit argument, but the exact
challenge ciphertext is prohibited under **every** mask.
Nothing here accepts externally supplied share values or
authenticates a compromised process that could change its answers.

The adversary receives public parameters, polynomially many
classical trusted decryption queries, one equal-length message
challenge, and adaptive snapshots of one credential domain
plus 63 physical sites. Those snapshots disclose exactly the
long-term keys specified by the roster policy. They do not
reveal the trusted decoder's memory, challenge sender state,
share plaintexts outside that policy, or a decrypted message
log. A quantum computation can choose the classical queries.
The primitive assumptions are QPT security with classical
signing, decapsulation, and decryption queries, not claims
about quantum superposition access to the decoder.

## 2. Block same-verification-key variations first

Sample the outer challenge's ephemeral verification key vk*
at the start, but do not hand it to the adversary in advance.
Reject every decryption query using this key in the modified
game. An exact challenge query is already illegal.
Any other valid signed (body, signature) pair under vk* is
a strong one-time forgery: this includes signing the identical
body with a different signature, and any valid prechallenge
trial under the not-yet-revealed key. A simulator can verify
every query publicly and submit the offending pair. It asks
its signing interface to sign only the challenge body.
Thus the game change costs at most a one-time forgery term
per challenge bit. This hybrid comes **before** witness
guessing, so its loss is not divided by the topology floor.
This signature is a binding device, not sender identity.

## 3. Use the passive topology witness against active queries

Choose the [same hidden witness](witness/TOPOLOGY_WITNESS.md)
W before the interaction, independently of the adversary.
It has size at most 19. It admits a normalized secret shift
zero outside W. For every legal final disclosure pattern E,
the witness survival probability p(E) is computable and
at least lambda=667/21088616915084640.

Before any disclosure touching W, abort. On surviving
transcripts retain the final decision with probability
lambda/p(E); otherwise output a fixed bit. In the real
coupling, the hidden witness changes no reply before the
first guarded read. The complete transcript distribution
before censoring, **including the trusted decoder replies**,
is independent of W. The classical witness variable can
therefore be averaged on each full real transcript. Its
retained mass is exactly lambda, so the difference of
the two retained output probabilities is lambda times
the real distinguisher's difference. The argument still
works for a quantum internal state with a classical transcript:
it is a scalar multiplier on each classical branch, not a
measurement of the internal state.

In the guarded game, replace the wrapping keys for the
challenge native capsules at witness slots with independent
uniform keys, one slot at a time. At the selected test slot
in a KEM IND-CCA hybrid, relay all other capsule openings
to the KEM decapsulation oracle; for the exact challenge
capsule use the supplied real-or-random candidate key instead.
That exact capsule is never forwarded to the KEM oracle after
challenge. Generate the KEM challenge when the outer challenge
is requested: prechallenge openings can be forwarded in the
ordinary two-phase IND-CCA experiment. Assume the native KEM
oracle definition provides genuine prechallenge decapsulation
and forbids the challenge capsule only in phase two.
The guard aborts before handing out the test secret key.
All other slot keys are generated by the simulator. The
decoder can apply its entire deterministic reconstruction and
outer AEAD in this hybrid because it sees the necessary
candidate wrapping key and can compute the shares.

Once these wrapping keys have been randomized, mark every
postchallenge reuse of a witness-slot native challenge capsule
as an invalid share. To justify this change, a packet with
vk* already fails. Any other verification key gives a
different authenticated label at the slot. A valid wrapping
ciphertext at that label under the randomized key is therefore
a **fresh AEAD forgery even if its bytes are the old wrapper**.
Use the one-time integrity assumption on the full
(nonce, associated data, ciphertext) triple, not ciphertext
bytes alone. This statement does not require all invalid
slots to cause whole-packet rejection: invalid slots can
be skipped, with the same trusted deterministic decoder.
In the random-key hybrid, native openings of all other
capsules are independent of the target random wrapper key;
the simulator can generate those native secret keys itself.
An integrity reduction can guess the first successful modified
opening among at most Q postchallenge decryption queries and
simulate invalidity up to that query, paying Q if the
integrity definition has no verification oracle.

Now replace each witness wrapper's encrypted field symbol by
a dummy symbol, by one-use AEAD confidentiality. There is
no oracle opening of any such wrapper under its candidate key,
because exact native capsule reuse in those slots has already
been suppressed. Outside W the genuine joint share vector
is independent of S: the normalized shift is a bijection
between each pair of secret slices and is zero outside W.
No query in this hybrid reintroduces an observation of any
of the omitted true shares. Other packets use actual keys
and their own reconstructed secrets; their responses can
be simulated using the same public algorithms and the
non-challenge-input secrets known to the simulator, with
the challenge capsule reuse rule. In particular the outer
challenge AEAD key can remain unknown to this simulator:
sample the shares outside W from the S=0 slice, and use
an independent uniform outer key supplied by the AEAD
challenge. The outside-vector distribution is identical.
Only the challenge body's outer AEAD depends on the
unknown key. One-use AEAD confidentiality now closes the
message challenge. No related-key assumption for shifted
share sums is needed.

## 4. What the bound means

Measure distinguishing advantage as the absolute difference
between output-one probabilities for the two challenge bits.
Write e_sig and e_int for forgery probabilities, e_kem and
e_share/e_outer for the corresponding distinguishing bounds.
For s≤19 and at most Q postchallenge decoder queries, a
conservative reduction estimate is
```
  Adv ≤ 2 e_sig
        + [2s(e_kem + Q e_int + e_share) + e_outer]/lambda
        + statistical sampling error.
```
Same-key signature rejection is paid outside lambda.
The factors 2 account for changing both challenge-bit games;
e_int can alternatively be replaced by an appropriate
Q-query integrity bound. The guard/thinner needs the same
exact expected-time or truncated sampling convention as the
passive proof. The floor still costs about 44.846 bits by
itself; it is not a concrete bit-strength claim. Query/time
loss for integrity and any decapsulation costs must be
accounted for separately.

For matched [FIPS 203 ML-KEM-768](https://csrc.nist.gov/pubs/fips/203/final)
capsule size (1,088 bytes), 32-byte share, and 16-byte
inner authentication tag, the 160 slot records use
181,760 bytes versus 185,168 for 163 records under the
same framing, saving 3,408 bytes. Excluded: the one-time
verification key and signature, outer ciphertext/tag,
metadata, requests, and replies. The stronger
one-time signature and one-use AEAD assumptions must be
verified for any parameters selected later. The 16-byte
tag is a size illustration, not a security target.
Encryption takes 160 encapsulations and wraps; a decoder
may use the original 104 successful replies for a known
honest outage mask, but in an active input case it may
process all 160 before returning generic failure. Neither
performance nor operational timing was tested.

This does not improve native KEM cryptanalysis or beat
single-recipient ML-KEM/RSA/ECC on size or speed. It provides
a scoped policy composition and preserves topology-aware
disclosure protection in the presence of a trusted
chosen-ciphertext interface. It does not address malicious
share-server replies, key rotation/refresh, multi-challenge
security accounting, side channels, host or service
authorization, or quantum oracle access. No Lean or
independent review for this active-envelope proof.
