# Protected-state frontier for deterministic arbitrary-return recovery

This is defensive theory for the same synthetic fixed-geometry service as
the 384-byte public-sketch result in PR #141. It changes exactly one core
premise: the genuine protected state is now available at the decoding
boundary but not in the public transcript. The authenticated/genuine
input premise is retained. It does not assert actual KEM security,
authenticated delivery, or security of a decoder that exposes its work.

## Precise standalone model

A uniformly sampled polynomial P of degree <44 over q=2^256 is evaluated
at 64 distinct original locations. Receiver gets a known selection of 56
responses, up to 12 arbitrary replacements. The positions and wrong
values can depend on P, on all public data and even on the protected
state. This strongest replacement model is used for availability only.
No more than 56 target share reads are permitted. The receiver must
recover P with zero error and without rejecting in the promise region.
Let F be four distinct genuine evaluations already public. For the
lower bound fix a selected set containing those four; a decoder
promised all selections must cover this one. Use A for 28 additional
selected points, disjoint from those four. Let W be the entire new
public advice and S all protected classical advice available at
decoding. W and S can be randomized, nonlinear and correlated with P.
Any target-correlated confirmation answers or extra protected input
must be included in S; coins independent of P may be fixed for a
zero-error statement. All other relevant target-dependent public
information must be accounted for in F or W. No quantum advice
register is included in this entropy converse.

Privacy below concerns the *new public sketch* relative to pre-existing
observations, not the entire view of someone who gets target-dependent
share reads, decoder diagnostics, plaintext outputs, timing, protected
states, or other unmodeled side information. The gate only releases
its prescribed result; the mathematical proof of the sketch does not
enforce such access policy. For pure sketch masking one may include
any pre-existing side information independent of the fresh mask.

## Converse: full 3072-bit frontier

For fixed feasible w,s,f, projection of possible P onto the 28
coordinates in A is injective. Otherwise two different polynomials
with the same projection and f agree on at least 32 selected points.
Their selected codewords thus differ in at most 24 coordinates and
admit a common word within distance 12 of each: split the differing
coordinates into two blocks of at most 12 and copy each block from
one codeword. This would give the same complete input to the decoder
for different required outputs, contradicting zero-error recovery.
This argument works for every transcript in the support of a
randomized encoder. Hence H(P | W,S,F) <= 28 log2(q). Exactly 40
uniform field coefficients remain after F, so
```
3072 = 12 log2(q) <= I(P;W,S | F)
                    = I(P;W | F) + I(P;S | W,F)
                    <= I(P;W | F) + H(S | W,F).
```
In particular, if the new public transcript is perfectly private,
at least 3072 bits of conditioned protected entropy are necessary.
This bound does not claim that an unbounded-advice randomized
encoder of a different wire format still needs 384 public bytes.
For a uniform target with other independent prior information the
right entropy argument is just the one shown; for nonuniform targets
the lower bound is H(P|F) - 28 log2(q), if positive.

## Achievability at every whole symbol

Use the prior exact Reed–Solomon recovery on 56 selected evaluations
and 12 virtual evaluations, at distinct points outside all 64
original locations. The virtual evaluations form a vector V of
12 q-ary symbols, independent and uniform conditioned on F. Prior
art for evaluation codes and distance is [Reed and Solomon,
1960](https://doi.org/10.1137/0108018); the contribution here is
the exact protected-information frontier in the matched model.

For h in 0..12, provision h fresh independently uniform field
symbols R through a protected shared setup. Sender sends 12
symbols: h of the virtual evaluations plus the matching pad symbols
(field addition), and the remaining 12-h evaluations in the clear.
No target-correlated data other than the genuine resulting W need
travel. Receiver unpads, then runs one polynomial-time
Berlekamp–Welch linear solve with 68 points, division and distance
check. The virtual values are exact, so two distinct candidates
differ at at least 25 combined points, and there is always exactly
one within radius 12. This remains true even when replacements were
chosen after seeing public W or directly knowing P. The only private
component calls are still the 56 original reads. The inherited
separate final confirmation can remain if required for another
layer, but is not required for this recovery theorem.

Here H(R|W,F)=h log2(q), since masked coordinates were uniform
given F and the unmasked virtual coordinates. I(P;W|F)=(12-h)log2(q);
the clear coordinates give exact independent equations and the masked
coordinates are uniform independent noise. Thus equality holds.
With h=12 the conditional polynomial rank/ambiguity is restored
from 28 to 40; in fact W is uniformly independent of P and every
pre-existing observation jointly independent of the fresh pads.
No computational encryption or random oracle is needed for this
claim. If post-session disclosures reveal d distinct mask symbols,
they expose exactly d additional independent evaluations in this
uniform example, up to all h. This is explicitly not confidentiality
against the receiver or against pad exposure.

For J independently uniform targets with their respective initial
F data, apply the injective projection componentwise to a joint
transcript and protected state: a common received 56-vector per
session gives a common joint input whenever every 28-projection
agrees. Thus joint secrecy and zero-error decoding require at least
3072J bits of conditioned *joint* protected entropy. This joint
bound assumes independent allowed radius choices across sessions and
counts all protected state/changes jointly; it does not rule out
computational key expansion. Reusing a one-time mask reveals the
relative virtual vectors and does not meet joint perfect secrecy.
Fresh pads meet equality.

## Costs and separately conditional post-quantum transport

Pre-shared one-time mode uses 384 new wire bytes, 384 fresh protected
bytes per target and no additional component calls. On the reference
70,272-byte payload its sketch-only total is 70,656, 29 more than
the 355-byte fixed-fault codec, which had ≤57 ideal reads including
fingerprints/confirmation and could reject in its promise region.
The exact deterministic availability claim in the pre-shared mode
presumes the genuine/authenticated message and correct provisioned
pad. It is not a guarantee under wire tampering or bad pad setup.

An optional, entirely computational alternative assumptions profile:
one separate, independent public-key encapsulation yields its
protected session key, and a domain-/session-separated 3072-bit
pad is derived using a quantum-secure keyed expansion. For a single
challenge sketch (or a specified multi-session extension), assume:
(i) independent authenticated recipient public key and target-independent
encapsulation; (ii) the KEM challenge secret can be replaced by an
independent uniform key in the *actual* quantum side-information
and oracle setting of the public sketch, with advantage δ_KEM;
(iii) the 3072-bit expansion for that key and the visible context
can then be replaced by uniform bits with advantage δ_pad in that
setting. The second replacement must be valid with any retained
quantum oracle interfaces, context, and allowed key usage. These
are premises of the hybrid, not consequences of naming a KEM or
calling a hash. In particular classical PRF security alone is not
a QROM proof; compare [Boneh et al., Random Oracles in a Quantum
World](https://arxiv.org/abs/1008.0931).

Each replacement changes public-view distinguishing advantage by at
most its assumption, since the rest of the challenge sketch is
the same efficient postprocessing on the chosen pad, including any
same-conditioned auxiliary distribution permitted by the assumption.
After both replacements W is exactly independent of P (relative to
existing auxiliary data) because of the fresh uniform pad. Thus the
conditional extra sketch distinguishing advantage over an otherwise
identical simulation is at most δ_KEM+δ_pad. This is a passive,
public-sketch hybrid only, no adaptive decrypt/disclosure/progress
or key-use interface added. Any observable behavior driven by real
decoding requires its own simulation and is not inherited here.
No quantitative assurance or concrete cipher instantiation follows.

For size arithmetic only, [FIPS 203, Table 3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf)
gives ML-KEM-768 ciphertext 1088 bytes and shared secret 32 bytes;
a *separate* bootstrap at that size gives 1472 new bytes, hence a
71,744 total on the same reference and 1117 more than the fixed-fault
sketch. This excludes any new framing/authentication/public-key
distribution and adds one protected decapsulation to the 56 private
reads. Computational expansion from a 32-byte shared secret cannot
satisfy the information-theoretic 3072-bit converse. The distance
guarantee holds conditional on exact agreed pad and genuine inputs.
An actual KEM may fail agreement, and a mismatched pad can invalidate
the virtual-symbol promise; merely naming a KEM does not guarantee
deterministic correct-key-or-reject on that branch. Independent
stronger agreement or verified protected delivery is an additional
premise; authentication/failure handling may cost more.

## Checker scope

Run python3 check.py. It uses only synthetic finite-field records.
It exhausts the small conditional-uniformity and decoder cases, checks
0/1/2 protected-symbol frontier fixture, exact joint-pad control,
and reuses the previous full 64/8/12 geometry check in the field of
256 elements (not 2^256). These are exact controls, not extrapolated
security estimates; no Lean or real system verification is asserted.
