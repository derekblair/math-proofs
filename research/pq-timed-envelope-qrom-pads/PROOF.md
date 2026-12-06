# Removing the adaptive clean-witness factor in timed envelopes, in the QROM

## Claim and model

The starting authenticated timed envelope wraps one Shamir share per
independent credential. It admits pointwise scheduled recovery after
f live credentials become unavailable, and privacy against arbitrary
out-of-guard snapshots plus b individually chosen exceptional credential
openings. Write r=b+f+1 for the share/color count. Correctness inputs
must contain a credential in any b+1 distinct colors. Each credential
used for the target has its entire residency in the guard; ordinary
outside snapshots cannot expose it. The existing minimum enrollment and
wire bounds do not change here.

For one predeclared target envelope containing J independent credential
versions, add one **domain-separated hash evaluation on each KEM pad**.
In the QROM with at most q external quantum queries to this pad oracle,
the real-versus-uniform session key guessing gap, measured as an
acceptance probability difference, is at most

    4 q sqrt(J (epsilon_KEM + 2^(-k))) + 2 epsilon_sSUF + 2 epsilon_corr,

where k is the KEM shared-secret bit length. KEM security is the
worst-case single-challenge real-versus-uniform distinguishing gap
of an ordinary QPT algorithm at the simulation resources. Independent
hash access is simulated in that algorithm, not supplied by the KEM
assumption. Signatures are strongly unforgeable for classical
chosen-message service access with QPT computations; epsilon_corr is
the total relevant honest-decapsulation failure probability. The
mathematical result exhibits a **different** tradeoff: no factor
binom(r−1,f), at the cost of ideal hash model, query dependence and
square-root loss. It is not uniformly stronger.

The target job, schedule, per-wrapper public key label and reserved
object ID are fixed before setup and do not depend on keys or previous
transcripts. Each target wrapper has a distinct credential identity.
Private inputs are independent and trusted, senders and enrollment
remain uncompromised, and honestly issued unrelated envelopes may be
requested adaptively (with unique non-target object IDs). The issuer generates the bytes with trusted sender keys, not by signing attacker-supplied wrapped ciphertexts, and no other issuance interface can sign into the reserved target object namespace. Only hash
queries can be quantum-superposed: exceptional opening, snapshot,
issue, verify/use and decapsulation calls are classical. Target
decapsulation is excluded, and an outside snapshot reveals only
non-target credentials. The challenge is a KEM header and candidate,
not also a payload correlated with the challenge secret. Honest
delivery, no forbidden key cache leaks, and no in-window authorization
to read the target plaintext/key are separate operational assumptions.
No service compromise, public-sender IND-CCA, coherent private-key
oracle or security of a concrete hash as a random oracle is claimed.

## Construction and correctness

Let K be uniform in GF(2^k) and sample an otherwise uniform polynomial of
degree at most b with constant K. For r ≤ 2^k−1, at each of r distinct nonzero field
points let S_color be its share. For target credential i run independent
Encaps(pk_i) to obtain (C_i,P_i), and set

    X_i = injectively_encode(domain, object_id, slot_i, P_i),
    M_i = H(X_i) XOR S_color(i).

The originator signs the immutable canonical envelope, including
object ID, credential versions, slots, group, purpose and all C_i,M_i.
Distinct slots prevent programmed-point overlap even if two pad
strings collide. Distinct object IDs keep every external honest
issuance hash computation away from these target oracle coordinates.
All honest transport and registry operations have separate domains
and evaluate no reserved target pad points except the target sampling
just described. An authorized recovery decapsulates appropriate
live credentials and interpolates from b+1 colors; masks are k-bit.
Thus the hash requires one evaluation per emitted component and one
per consumed component, with no new transmitted per-component bits
assuming the original authenticated IDs and slot order are retained.

## Quantum confidentiality proof

First replace the nonchallenge use/decapsulation interface by the exact
honest signed issuance table. New valid bytes/signature pairs are a
strong signature forgery even if the bytes were signed previously;
exact replay of a nonchallenge object has its recorded value if its
eligibility condition holds. On the first discrepancy use the signature
forgery or correctness event. This pays epsilon_sSUF+epsilon_corr in
each bit world. Namespace separation and this simulated interface mean
that all remaining legitimate internal computation outside target
sampling uses only ordinary independent randomness or non-target hash
points.

**Early programming game R.** Presample target encapsulations, K and the
polynomial, and sample independent uniform M_i before any adversarial
interaction; publish header/candidate at the actual requested time.
Start from a random baseline H_0 and define H_R(X_i)=M_i XOR S_color(i)
at every target X_i, with H_R=H_0 elsewhere. This is exactly the
conditional law of the original random oracle and header: conditioned
on the polynomial, ciphertexts and all P_i (hence X_i), the mapping
from the J independent target hash outputs to the J independent
masks is a bijection. Prechallenge queries are therefore included
in the equivalence, not discarded.

**Open-then-program game I.** Leave the same target points on H_0
until the corresponding private credential is first exceptionally
opened, and then set H(X_i)=M_i XOR S_color(i) immediately *before*
sending the opening reply. Repeated requests for that identity
do not add disclosures. Programming is only a proof device, not
a requirement imposed on any protocol user. At all times, unexposed
point H values depend only on the independent H_0 and M_i, not on
K or any unexposed share. At most b colors ever need a share. The
joint distribution of any k0≤b such distinct shares, conditioned on K,
is independent uniform by the degree-b polynomial's Vandermonde
rank. This also implies online adaptive privacy: lazily sample an
independent uniform field element as each new color is first
opened, and reuse it for later wrappers of that color. This yields
exactly the same sequential law even if the next opened identity
depends on quantum queries and the candidate: all other computation
can reference only the already sampled share values, not the
latent polynomial. Consequently in I the candidate can be K or
independent uniform with identical entire observable joint state.

**Bound the real/ideal quantum difference.** Within one candidate world
consider q external queries, padded after termination by no-ops.
For query t in I let a_(t,i) be the squared amplitude mass on X_i
on branches where credential i is still unopened; average over
all sampled randomness and classical transcript/control. Distinct
X_i make these events orthogonal. The two hash query unitaries
agree outside the direct sum of those target subspaces; on that sum
their difference has norm at most 2. On the ideal prefix state
the trace distance added if that query alone uses R's rule is at
most 2 sqrt(sum_i a_(t,i)), by purification (classical transcript
can be purified into a record inaccessible to the adversary).
All later channels are the *same* in this adjacent hybrid: use
the same future R rules and process the actual classical
opening decisions/snapshots of that hybrid. They contract trace
distance. Classical openings change bookkeeping in both games
identically; only evaluation rules at that instant differ, and
there is no additional external observation of the reprogramming.
A standard telescope with ideal prefixes and real suffixes bounds
the one-world final gap by
2 sum_t sqrt(sum_i a_(t,i)). Padding preserves the reference and
the total number of actual queries.

**Single-key reduction for query mass.** For q=0 the quantum-query term is already zero. For q≥1 fix i. Embed a single IND-CPA
KEM challenge pk_i,C_i,P* and simulate the ideal game in a fixed
candidate world, aborting if i is opened. Choose t uniformly from
1,…,q. If still running and reaching the chosen query, measure
its input and accept iff it equals encode(domain,target,slot_i,P*).
No value P* is needed or used anywhere prior to that measurement
or the earlier forced abort: the mask M_i is uniform, the
hash point is unprogrammed in this interval, and all computations
for other slots, ordinary other-object issue, and table-based
decapsulation are under independent non-target points. The
authenticator, signing key and unrelated KEM keys are generated
by the simulator; it does not need i's private key. A challenge
given as a real pad measures exactly average_t a_(t,i). With a
uniform P*, the entire non-aborted prefix is independent of P*,
so the accepted probability is at most 2^(-k). If the baseline
oracle is independent from the KEM primitive, the reducer
simulates it for all of its polynomially many classical (including all honest issuance) and
quantum evaluations using a 2Q-wise independent polynomial
oracle, where Q bounds total coherent-query equivalents
(Zhandry's exact finite-query result). Replacements at revealed
points are evaluated as coherent local overrides, not as new
random queries. Thus average_t a_(t,i) ≤ epsilon_KEM+2^(-k).
Cauchy–Schwarz yields a one-world upper bound
2q sqrt(J(epsilon_KEM+2^(-k))). Combine both candidate worlds,
the exactly identical ideal game, and signed-table errors.

This proof does not borrow an assumption that adaptively exposed
pads remain indistinguishable after opening. In the probability
reduction for a particular slot, the run halts before that opening.
It also does not measure and continue the actual attack algorithm:
measurement appears only in the independent auxiliary query-mass
reduction. The core telescoping technique is an elementary
one-way-to-hiding type argument; research priority for this
specialized bound and combination is unresolved.

## Separate agent/API observation game (unconditional limitation)

Suppose an API returns a classical observable Y distributed by a
public conditional channel W(y|K), in an ideal otherwise hiding KEM
interface. The question is now whether the candidate has the key
used to create that observation or is independent uniform, not whether
an unauthorized ciphertext can be decrypted. The two joint laws
are P_K(k)W(y|k) and P_K(k)P_Y(y). Their optimal statistical
acceptance-probability gap is exactly

    TV(P_{K,Y}, P_K P_Y) = E_{k~P_K} TV(W(·|k), P_Y).

If Y=g(K) deterministically and p_y=Pr[g(K)=y], this is
1−sum_y p_y²; in particular a uniformly distributed one-bit
key-dependent observation yields a 1/2 statistical gap despite
not revealing the key. The equality is purely distributional
(membership in an optimal distinguishing event may not be
efficient for arbitrary unknown W). Key-free observable metadata
has zero gap in this idealized channel when genuinely independent,
not merely when the API hides its raw key. Product-level
authorization, allowed output boundaries, logs and caches therefore
require a separate notion; this theorem does not assert that a
specific application API leaks anything. Legitimate target read
authority cannot be erased from an agent already holding that output.

## Evaluation and prior

The unchanged finite scheduling result permits 189 enrolled
keys instead of 3,072 in the n=32,b=f=1 grid, with 5,955 rather
than 3,072 wrappers. This QROM modification does not alter those
numbers or the FIPS 203 ML-KEM-768 component sizes (1,088 ciphertext,
32-byte pad, 1,184 public and 2,400 encoded private bytes).
For b=f=1 the previous proof is likely quantitatively preferable;
here the extra hashing buys a different asymptotic reduction.
To see a regime where the analytic bound matters, for the
hypothetical inputs r=129, b=f=64, J=258, q=2^16, k=256
and epsilon_KEM=2^(-192), the clean-witness standard-model
upper term is approximately 2^(-58.8) versus approximately
2^(-74.0) for the QROM term (both before signing/correctness).
These are illustration inputs, not an estimate of achievable
ML-KEM security or a recommendation for those settings. The
comparison uses a fixed target header, not all wrappers across all
jobs. For small f or smaller assumption gaps the original linear
or polynomial witness loss can dominate. No cycle-time or install
benchmark is claimed.

* [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final),
  [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final) specify
  component schemes; [NIST SP 800-185](https://csrc.nist.gov/pubs/sp/800/185/final)
  specifies injective tuple syntax/hash tools, not actual
  random-oracle behavior. Shared sponge domains do not in themselves
  constitute a proof of independence; a real hash deployment is
  outside the theorem.
* [RFC 9629](https://www.rfc-editor.org/rfc/rfc9629.html),
  [RFC 9936](https://www.rfc-editor.org/rfc/rfc9936.html)
  specify a standardized CMS KEM+KDF+key-wrap recipient construct;
  they do not directly implement this threshold snapshot game.
* [Grilo–Hövelmanns–Hülsing–Majenz](https://www.iacr.org/archive/asiacrypt2021/130900241/130900241.pdf)
  and [Measure-Rewind-Extract](https://eprint.iacr.org/2024/777)
  are primary QROM reprogramming/O2H literature;
  [Zhandry](https://eprint.iacr.org/2012/182) supplies the
  efficient independent oracle simulation.
* [Jaeger](https://eprint.iacr.org/2024/727) proves richer adaptive
  compromise compositions in idealized models; [Yang et al.](https://eprint.iacr.org/2020/1080)
  analyze receiver selective opening more generally. Here one
  target's computational key indistinguishability leverages
  threshold share privacy, not a general selective-opening simulator.

The written computational proof is not formalized in Lean. Controls
verify arithmetic and ideal finite examples; they do not test an
actual cryptographic implementation.
