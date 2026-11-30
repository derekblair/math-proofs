# Authenticated epoch threshold policies with adaptive openings: formula-size loss

## Claim and scope

A designated honest publisher can encapsulate a fresh uniformly random λ-bit
key to credential bundles satisfying an arbitrary public monotone Boolean
**formula** with L leaf occurrences. The target formula and version labels are
fixed before the registry public keys are sampled. An adversary may adaptively obtain any
credential private keys before or after the targeted encapsulation, even
choosing openings in response to the header and candidate key, provided their
final pooled credential set does not satisfy the challenge formula. The
authenticated chosen-ciphertext distinguishing gap is bounded by

    2 L ε_KEM(T') + 2 ε_sSUF(T'') + 2 ε_corr,

where component KEM security is ordinary single-challenge IND-CPA, the publisher
signature is strongly unforgeable under chosen-message attacks, and all oracle
I/O is classical (the adversary and reductions can run quantum computations).
The gaps are maximum differences in output-one probabilities, not winning
advantage over 1/2. Costs T', T'' include simulating the polynomially bounded
experiment. Correctness error ε_corr is the total probability that at least
one wrap decapsulation in any honestly issued test envelope would disagree
with its encapsulation secret. This term is zero for perfectly correct
ingredients and at most the sum of the relevant honest-wrap failure
probabilities otherwise. This is an authenticated private-sender KEM, **not**
an ordinary public encapsulation primitive; arbitrary malicious senders are
not covered. No hardness assumption, security level, standardized replacement,
implementation, or deployment claim is made.

In the two-terminal series-parallel graph version a credential set is qualified
iff it connects the terminals. A static disjoint cut-witness proof can require
2^n witnesses on n parallel length-two paths. The adaptive formula proof
requires only 4n single-key distinguishing terms for that family.

## Exact experiment

The enrollment authority honestly generates independent KEM keypairs per
opaque credential version. The publisher is given authenticated public keys
and has a separate trusted signing key. The publisher issues canonical
envelopes for requested valid contexts (globally unique object ID, protocol
domain, epoch, formula, ordered version IDs and every wrap). The adversary can
choose the challenge time and fresh object ID for that fixed target formula,
submit other valid requests and learn their
envelopes and fresh independent keys, expose arbitrary version private keys,
and make adaptive syntactic decapsulation requests addressed to a registered
recipient. All queried inputs and replies are classical. The adversary sees
a KEM challenge envelope and either the matching fresh key or an independent
fresh key. A query on the exact challenge envelope is always excluded, for all
recipients. An unauthorized recipient never receives a key. The game
counts output 1 only if the final challenge formula applied to the full pooled
set of exposed versions is false (equivalently, reject both challenge worlds
as soon as goodness is irrecoverably violated). For a conforming adversary
this is the ordinary distinguishing gap in this interface. Enrollment and
issuance neither derive new private keys from old ones nor copy wrappers or
secrets between objects. Publisher secrets, current or historic payload keys,
receiver session-state snapshots and signing-key compromise are not exposed
by the credential-opening oracle. The recipient API does not act as a general
edge decapsulator, log shares, or disclose branch-specific failure details.

Adaptive rotation is modeled as enrolling independent replacement versions
and subsequently choosing policies over those versions. Issuing a new version
neither magically heals an old disclosed credential nor invalidates an old
signed envelope. A fresh object can use AND to require an unexposed factor
alongside already exposed factors, or OR to allow ongoing service using an
alternate bundle, but OR is safe only if no union of exposures satisfies it.
History is determined by version IDs: opening a new version does not expose an
old one under independent enrollment, whereas retaining a version preserves
its exposure status. No rollback, payload replay, delivery ordering,
sender-compromise resilience, zeroization or trusted-clock claim. This is not
collusion-resistant ABE: pooling is explicitly the model.

A fixed finite menu also permits adaptive target selection: multiply each
menu entry's output event by the indicator that it was selected, then sum its
security gap. The KEM term is at most 2·ε_KEM·(sum of leaf counts over the menu);
the signature and correctness terms are charged just once outside this
partition. The indicators are evaluated on reached transcripts. Arbitrarily
large adaptive menus do not get a claimed linear bound in realized size.

## Construction

Let keys/shares be elements of the group of λ-bit strings with XOR. Label each
leaf with one credential version. Encrypt a predetermined payload key M into a
public formula as follows:
* Leaf: run the credential's KEM encapsulation to get (C,P) and emit (C,P⊕M).
* OR: recursively encode M in both children, with fresh encryption randomness.
* AND: choose S uniformly; encode S in the first child and M⊕S in the other.

A KEM encapsulation sets M uniformly. The publisher signs the canonical entire
envelope; a recipient verifies this before processing wrapped shares. To recover,
a receiver evaluates an available satisfying subformula, choosing a deterministic
branch at OR and XORing at AND. Correctness follows by induction. Fresh,
independent randomness is required for every encapsulation, including repeated
credential labels. Adopt a standard injective serializer; verifier mismatches
return only failure. The one envelope signature need not certify individual
selected branches; it binds the ordered formula and all its leaves.

## Proof: unnormalized adaptive probability invariant

First remove chosen ciphertext interaction with two standard games, one
for each challenge world. Keep a table of exact honest signed envelopes and
their honest session keys. A requested decapsulation of the forbidden
challenge envelope is rejected as specified. Reject any non-table envelope;
for an exact nonchallenge table entry, consult public recipient bundle metadata
and return the stored key if authorized, or failure. Acceptance of any valid
message/signature pair absent from the exact table gives a strong signature
forgery, including alternate signatures on previously signed bytes. Exact-table
answers match true calls except on an honest decapsulation failure. This
costs at most 2 ε_sSUF + 2 ε_corr. This simulation never decapsulates a
challenge wrapper. It also works when the publisher signing routine is
implemented as an oracle inside a reduction.

Now show the following stronger induction for any polynomial environment
in the simulated game. At a selected subtree F it can choose arbitrary
messages m0,m1 and arbitrary correlated state at challenge time; it sees
Encode_F(m_b) with fresh randomness. It can continue with adaptive opens,
other ordinary encodings, auxiliary simulated oracles, and any output test.
The two experiments may use identical environment code. Assume its counted
event Z logically implies that its final exposed set does not satisfy F.
Then |Pr[Z|b=0]−Pr[Z|b=1]| ≤ 2 L_F ε_KEM. All extra credential keys can be
generated by the simulator; the only private key it cannot furnish is the
one single-key KEM challenger provides. Independent repeated compositions or
repeated occurrences of the same public key are generated with ordinary
public Encaps, which also returns their own pad. Events may depend on the
entire transcript and the challenge bit is unknown to the environment.

Leaf: use a KEM challenge under that leaf's credential public key. If the
environment asks to open its credential, stop with event false; monotonicity
guarantees this is exact for the event even if requested before challenge.
Replacing the leaf challenge pad by an independent uniform string changes
each probability by at most ε_KEM. Replacing it in both worlds gives the
same complete view up to forced stop, since the wrapped message is then
perfectly hidden. Other encapsulations under this same key do not need its
private key. All ordinary decapsulation interactions are simulated from the
exact signed table as above.

OR(F1,F2): move from (m0,m0) to (m1,m0) to (m1,m1). Event Z implies
both children are false on final exposures, so the two differences are
covered by the corresponding child bounds. Generating the other child at
that step uses one preselected message index, known to that step's simulator.

AND(F1,F2): partition Z into Z1 = Z AND NOT F1(E) and Z2 = Z AND F1(E).
For Z1 choose R uniform and encode R in F2 in both worlds, using the
F1 message challenge (m0⊕R,m1⊕R). This is the real AND distribution, under
either bit; Z1 implies F1 false. For Z2 choose S uniform and encode S in
F1 in both worlds, challenge F2 on (m0⊕S,m1⊕S); Z2 implies F2 false.
The partition is evaluated on *each final reached transcript*, never guessed
or imposed on the adversary. Sum the two probability differences. The
simulator for each child cannot need the challenge bit to generate the
other child's contribution. This makes the loss additive, not multiplicative.

KEM secrecy follows by sampling T,U independently uniformly, giving the
adversary T as candidate in both worlds, and setting (m0,m1)=(T,U) at the
root. The argument works even when the adversary retains quantum state
because simulations make classical calls and the one-time pad erases the
bit in the classical message exactly.

## Graph gap, controls, and cost

Under series composition identify one terminal and use AND; under parallel
composition identify both terminals and use OR. With fresh independent
interior potentials and fixed endpoint XOR, the resulting ordered leaves
are edge potential differences. Equivalently this is a two-terminal
series-parallel incidence-vector encoding. Exposed edges recover the root
secret exactly when they connect terminals (otherwise flip every potential
in the source component by the same value as a witness).

A static-cut method selects in advance a family of change supports for
potential shifts that preserve all exposed edges and flip the root bit.
Example: n internally disjoint two-edge paths. For each of the 2^n ways
to expose exactly one edge of every path, the *only* allowed support that
flips the root bit is the complementary cut: it must contain an edge of
every path and must avoid exposed edges, leaving exactly one choice per
path. Therefore any such fixed family must list all 2^n supports and
has summed cardinality n·2^n. This is a limitation only of this fixed
disjoint-support method, not a lower bound on all security proofs. The
adaptive formula proof costs 2·(2n) KEM distinguishing terms in the
same model.

In a second family, AND of d two-leaf ORs, a policy with 2d leaf wraps
admits 2^d minimal satisfying bundles. At d=16, there are 32 wraps and
65,536 minimal bundles. With ML-KEM-768 (1088-byte ciphertext, 32-byte
pad) and ML-DSA-65 (3309-byte signature), raw cryptographic fields total
39,149 bytes, excluding policy/registry IDs, formatting, payload,
enrollment and transport. This is an encoding benchmark and not a
comparison with best broadcast encryption or post-quantum ABE; naive
materialization of minimum bundles is not required by prior art.

The check script exhaustively checks tiny GF(2) ideal-sharing laws,
the static cut-support counts, and explicit wire arithmetic. The Lean
component checks the OR/AND additive gap-combination inequalities and
concrete counts. Neither proves a cryptographic assumption, security game
semantics or primitive directly.

## Prior and source boundaries

* Benaloh–Leichter, [Generalized Secret Sharing and Monotone Functions](https://viterbi-web.usc.edu/~shanghua/teaching/Fall2014-476/BenalohLeichter.pdf),
  CRYPTO 1988: AND split and OR replication are classical, not claimed new.
* [KEM Combiners](https://eprint.iacr.org/2018/024), PKC 2018, and
  [Post-Quantum Security for the Extended Access Control Protocol](https://eprint.iacr.org/2023/352):
  robust public KEM combiners address a different malicious encapsulation
  model; the present signature-gated result does not replace them.
* [Adaptively Secure Broadcast Encryption](https://eprint.iacr.org/2014/757)
  covers standard collusion-resistant broadcast and directly discusses
  trivial multi-recipient adaptive encryption; the policy here is a
  formula of pooled credential versions, not a recipient set. The adaptive
  setting of [How Multi-Recipient KEMs Can Help the Deployment of Post-Quantum Cryptography](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/how-multi-recipient-kems.pdf)
  is the important OR-only comparator; the mixed AND/OR event decomposition
  is the distinguishing proof feature examined here.
* [Possibility and Impossibility Results for Receiver Selective Opening Secure PKE in the Multi-Challenge Setting](https://eprint.iacr.org/2020/1080)
  and [Let Attackers Program Ideal Models](https://eprint.iacr.org/2024/727)
  study stronger and more general selective-opening/adaptive simulation
  models. Our restricted single-challenge invariant is not a general SO
  result. [RCCA](https://www.iacr.org/archive/crypto2003/27290563/27290563.pdf)
  distinguishes replays and benign transformations; this system does not
  provide public or private challenge rewrapping.
* [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) and
  [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final) supply sizes and
  potential ingredients; standards do not certify this combination.

Exact-priority claim for the policy-specialized adaptive proof and
fixed-cut/compositional loss separation is unresolved. This is an
independent defensive result in a stated restricted model, not a claim
to have invented formula secret sharing or a new hardness assumption.
