# Two-snapshot collapse and a quadratic rotation separation

## Model

Time is integral, both directions unbounded. A trusted enrollment service
installs independent credential secret keys into a designated receiver or
one fixed cohort with identical credential state, and publishes authenticated
public keys. A credential k is resident exactly on its one closed interval
I_k=[s_k,e_k]; erasure at e_k and fresh enrollment at s_k are idealized.
No retained master derivation seed, wrap cache, or challenge plaintext is
part of the credential state. The sender and enrollment authority are
uncompromised. This is not a model for different recipient cohorts, hardware
leakage, delayed surviving copies, puncturing, rollback, or partial snapshots.

Each job j is a broadcast of one fresh key. It has an availability window
A_j=[a_j,b_j] and a wider allowed exposure guard G_j=[L_j,R_j], with
L_j≤a_j≤b_j≤R_j. Every credential used by the public recipient policy for j
must be usable throughout A_j: A_j ⊆ I_k. (Publication holds independently;
the ciphertext may not yet have been delivered.) The payload key is
reconstructible from fresh wrapped shares and all the prescribed credentials.
Each wrapper uses one distinct independent KEM invocation under a registered
KEM key; the counts below are for this explicit black-box credential model,
not for algebraic multi-recipient KEMs. A q-snapshot guarantee protects a
challenge job from an observer of the public corpus who adaptively takes up
to q full credential snapshots, all at times outside G_j, and pools them.
For lower bounds, arbitrary share combinations and additional authentication
are allowed; if all used credentials are exposed, correctness alone recovers
the challenge. Perfect availability is assumed in the combinatorial model.
In particular, no policy may wrap with an inactive credential and switch
its reconstructed OR branch as the job ages. Without the full per-wrapper
retention requirement the optimum theorem need not hold: for A=G=[2,4],
credentials on [2,3] and [4,4] in an OR policy provide pointwise availability
with no credential covering A, yet both are hidden from every
out-of-guard snapshot. Then the existence of a replacement of the policy
using a member of its existing registry is false. The nearest-two argument
is also scoped to intervals containing the job's availability window.

## Theorem 1: sharp collapse and exact enrollment optimizer

Any set of out-of-guard snapshots has the identical exposure of the used
credentials to at most two thereof: its largest snapshot time below L_j,
and its smallest snapshot time above R_j, omitting absent sides. Indeed every
I_k contains A_j, so if it contains any snapshot on a side, it contains the
nearest snapshot on that side. For finite adversarial queries this directly
applies. In particular the extremal possible pair (L_j−1,R_j+1) exposes all
and only the used credentials whose lifetime is not a subset of G_j.

Consequently, if protection is required against two pooled snapshots, any
valid multikey schedule must contain at least one credential satisfying

    L_j ≤ s_k ≤ a_j ≤ b_j ≤ e_k ≤ R_j

for every job. Otherwise the extremal pair exposes every used credential.
This necessity involves no restriction on how a wrapped secret is split
among used credentials. Conversely, choose one such credential per job
and use a single fresh authenticated KEM encapsulation. This protects
against arbitrarily many out-of-guard snapshots conditional on base
security. Thus one wrap per job and no extra credentials is optimal for
all jobs: any safe layered schedule's existing registry itself works,
using one in-guard credential per job.

The exact minimum number of credentials is the planar piercing number of
the rectangles [L_j,a_j] × [b_j,R_j]; pair (start,end) is a piercing point.
One may restrict to O(J²) candidate hits: in each point's family of hit
rectangles replace x by maximum lower x endpoint and y likewise. This
preserves all original hits and uses input coordinates. Conversely, embed
any finite family of rational axis-parallel rectangles via independent
translations of the two axes so all first-coordinate endpoints precede
all second-coordinate endpoints; clear denominators, or equivalently
replace by ordered coordinate ranks separately while respecting ties.
For each rectangle, read first-coordinate interval as [L,a] and the
second as [b,R]. All are valid windows, preserving the exact optimum
and using polynomial bit size. Using Fowler–Paterson–Tanimoto
(1981), the integer-input decision problem is NP-complete, even for
one receiver, with verification from the finite endpoint certificate.
The reduction also imports geometric approximations in both directions;
e.g. the randomized O(log log(opt)) factor and planar O(J log opt)
regime of Agarwal–Har-Peled–Raychaudhury–Sintos, subject to their stated
conditions. No new algorithm for geometric piercing is claimed.

## Theorem 2: exact one- vs two-snapshot resource gap

Let L_1<…<L_n<R_1<…<R_n. There are n² jobs (i,j) with
A_ij=G_ij=[L_i,R_j]. Exact availability plus single-snapshot protection
for (i,n) requires at least one used credential starting exactly L_i
and ending at least R_n: if every used credential started earlier, the
snapshot L_i−1 would recover everything. Independently, for (1,j) one
requires at least one used credential ending exactly R_j and starting
no later than L_1. The two sets of n requirements can share at most one
key, the [L_1,R_n] credential, yielding a lower bound 2n−1.

This is attained using the n row credentials [L_i,R_n] and the n column
credentials [L_1,R_j] (duplicate removed). For each job, if its exact
interval credential is present, use one fresh base KEM. Otherwise, use
one fresh KEM encapsulation under its row credential and one under its
column credential and take their XOR as the fresh key. Any single
out-of-guard snapshot misses at least one of those secrets: the live
intersection equals precisely [L_i,R_j]. In this construction one does
not need masked KEM outputs; no extra one-time-pad bytes are transmitted.

For pooled two-snapshot protection, Theorem 1 needs a key with exact
lifetime [L_i,R_j] for each job, hence exactly n² distinct credentials.
The gap ratio n²/(2n−1) tends to infinity. This separation is in the
full-retention model, not in general forward-secure encryption.

More precisely, for any enrollment cap m≥2n−1, with one-snapshot
safety for all jobs, the maximum count of two-snapshot-safe jobs is
h=min(m,n²). Each such job needs a unique exact-lifetime credential.
The minimum total number of wrappers across these jobs is 2n²−h
simultaneously: a one-wrap job's key must have the exact lifetime
(or a single snapshot would expose it), and every other job needs at
least two. The extremal row/column registry includes 2n−1 exact
credentials; use the remaining budget for arbitrarily chosen interior
exact credentials. Substituting single wraps for those jobs achieves
both optima. Nonuniform protected-job priorities can be met by selecting
the highest-value interior jobs after the boundary family when the
boundary registry is kept; this is not a general weighted optimizer.

## Exact cryptographic conditions and byte comparison

Canonical signed envelope binds sender domain, protocol version, job,
object identifier, credential versions and ordered KEM ciphertexts.
The designated publisher is trusted and signs only fresh generated
envelopes, not adversarial chosen wrapper bytes. A recipient checks the
signature before using KEMs, exposes only final session key or generic
failure in the CCA experiment, and never returns individual component
secrets. Exact challenge replay is excluded, and ingress is classical.
Use ordinary post-quantum single-key IND-CPA ingredient security,
strongly unforgeable sender signature, and correct KEM decapsulation.
The signature and correctness game-hop is the exact signed-table
simulation: answer only honestly issued nonchallenge envelopes from
the stored expected values, with same eligibility; any new valid
message/signature pair gives a strong forgery. This is authenticated
private-sender CCA, not standard unrestricted public KEM-CCA.

For a fixed predeclared challenge job, the single-wrap component costs
one KEM advantage. For a two-wrap component, partition the counted
acceptance event by the first of the two registered credentials never
included in the final snapshot set. Each restricts to legal transcripts
for that embedding. Embed one single-key challenge, encapsulate the
other leg honestly, and show the candidate as the challenger key XOR
the known independent other leg. It is the actual key in one world
and independent uniform in the other. An opening that includes the
embedded credential stops that partition with event false, even if it
occurs before challenge, because cumulative disclosure is monotone.
Sum the two differences. This gives the authenticated distinguishing
gap ≤ (1 or 2) ε_KEM + 2 ε_sSUF + 2 ε_correctness under classical
snapshot/decapsulation I/O and QPT computations. With an adaptive choice
among an a priori menu, partition by job and pay the sum of its component
costs over that menu, not the same constant. The ideal erasure/independent
installation assumptions are critical. An attacker holding a recipient
snapshot including session-key caches is excluded; no forward security is
claimed for plaintext already delivered and stored.

Illustrative raw sizes (FIPS 203 ML-KEM-768 and FIPS 204 ML-DSA-65):
1184 B per public credential, 2400 B per installed secret credential,
1088 B per emitted wrap, 3309 B per envelope signature. n=32 gives
1024 jobs. The one-snapshot optimum has 63 registry credentials and
1985 wraps; full two-snapshot protection has 1024 credentials and
1024 wraps. The full solution adds 1,137,824 public registry bytes
and 2,306,400 secret installation bytes per receiver for 1,045,568
bytes fewer wrapped ciphertext per complete corpus. Signature traffic
(3,388,416 B) is unchanged. These are raw cryptographic field counts;
IDs, registry authentication, payload, I/O, timing, layout and transport
are excluded. Where the same registry serves multiple independent
corpora inside the originally promised time windows, the savings repeat
while the install cost does not. The exact same-model baseline is
optimal, not a comparison with MLS or puncturable implementations.

## Prior and limits

* Green–Miers, [Forward Secure Asynchronous Messaging from Puncturable
  Encryption](https://isi.jhu.edu/~mgreen/forward_sec.pdf), IEEE S&P 2015,
  introduces arrival-tolerant puncturing and discusses exposure of
  undelivered messages. Canetti–Halevi–Katz,
  [A Forward-Secure Public-Key Encryption Scheme](https://eprint.iacr.org/2003/083),
  permits hierarchical derivation rather than charging independent
  version credentials. MLS [RFC 9420](https://www.rfc-editor.org/rfc/rfc9420.html)
  evolves state and uses retained per-message keys for reordering: these
  designs operate outside the whole-window/no-derivation model.
* [Bloom Filter Encryption](https://eprint.iacr.org/2018/199) explicitly
  trades time epochs, storage and false positives; it supports
  puncturing, not the exact whole-interval retention required here.
  [On Active Attack Detection in Messaging](https://eprint.iacr.org/2023/880)
  proves a puncturable-encryption state-size lower bound, distinct from
  this fixed credential scheduling optimum.
* Fowler–Paterson–Tanimoto [optimal packing and covering](https://doi.org/10.1016/0020-0190(81)90111-3),
  IPL 1981, supplies hardness; Agarwal et al. [Fast Approximation
  Algorithms for Piercing Boxes by Points](https://valis.cs.illinois.edu/research/papers/23/rect_net/)
  supplies algorithmic approximation and exact prior attribution.
* [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final), [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final),
  component standard sizes; [KEM Combiners](https://eprint.iacr.org/2018/024)
  explains why naive XOR is not general public IND-CCA. Signature-gating
  in a private-sender model is material to the stated theorem.

Exact publication priority of this time-snapshot model, optimum and gap
is not established. Formal code checks elementary interval lemmas and
arithmetic, not computational security assumptions, NP-hardness, or
an implementation. No operating-system or network work is performed.
