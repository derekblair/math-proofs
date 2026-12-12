# One cross-confirmation tag for a two-arm guarded KEM interface

Conditional defensive design theorem, not a new KEM primitive, standard,
or implementation. The example checks do not use real keys or systems.

## Model and two distinct obligations

Two fixed-suite public-key KEM components independently generate keys;
an honest sender independently encapsulates both to create the single
designated challenge record. Public keys and both component ciphertexts,
protocol/algorithm IDs, fixed ordered roles, intended peer/environment
context, and epoch/request scopes are bound into an injectively encoded
canonical public transcript T. The healthy arm's raw encapsulated key
is hidden, not T. No mutable outer headers or noncanonical aliases
change cryptographic identity; differing outer signatures do not
create a new cryptographic record. External origin/authorization, if
needed, is checked by a separate ideal gate. Anyone may submit
other syntactically valid frames in the combined decapsulation game;
an adversary-generated frame is not the designated honest-origin
record tested for fault integrity.

A trusted combiner receives raw component results over ideal channels
and releases only a combined key or uniform reject status to an
authorized caller. No raw key, intermediate PRF value, or equality
timing is disclosed by ordinary operation. An adversary can select
one fixed bad arm adaptively from the transcript (including after Test
or seeing the tag). Revealing that arm's long-term decapsulation key
and/or substituting any raw return value on that **same** arm is
permitted; it can learn the bad arm's genuine sender key. The first such
operation declares the identity, and future compromises/substitutions
must use it. The healthy survivor has neither key extraction nor
return substitution. Different faulty and extracted arms, active
malicious KeyGen/registration, access to the combiner's internal
values, stale authentication, and leaks of a healthy raw secret
through another protocol are not covered. A reject is always allowed
after malformed input or fault; availability is not claimed.

Two games:
* Conf: standard random Key-Test of the single honest challenge
  combined key versus independent uniform, with classical,
  transcript-adaptive combined decapsulation of other canonical
  records **after Test** plus the allowed single bad arm. Refuse
  the same semantic pair (T,tag) irrespective of outer wrapper
  or bad worker's supplied raw key. A status-only Check of that
  same pair never returns its combined key.
* Confirm: on the same honestly generated authentic record, count
  probability that a nonidentical substituted raw key passes the
  guard. Count all equality attempts under varied bad-arm bindings
  on that same T, including attempts with altered tags through
  the other interface, up to q. Observing one rejection exposes
  no stage/partial outcome. The property is stronger than excluding
  a wrong derived key: a distinct raw key yielding the same
  output is not itself wrong-derived release, but its acceptance
  is bounded too. An unchanged authentic raw return should pass.
  We do not assert that every raw or transcript change deterministically
  produces a distinct final application key.

The declared adversary can compute quantumly while choosing classical
API queries. For each potentially surviving arm assume its component
KEM has one-challenge IND-CCA security in that adversary class.
An actual classical/PQ hybrid does **not** promise PQ resilience
if the PQ arm is extracted and the classical arm is independently
broken by a quantum computer. No branch bound establishes an
assumption on a broken survivor. Truly correlated long-term KEM
keys/coins need a separate reduction. This is not the full NIST
security/compliance, QROM instantiation, or combined prechallenge
decapsulation game.

## Construction and standard assumptions

Let G_i map a raw shared key K_i to (A_i,B_i), where A_i is a PRF
key and B_i a binding string. Assume for uniform raw secret the joint
G_i output is computationally indistinguishable from independent
uniform (A_i,B_i), against the declared adversary. Separately assume
binding collisions on public G_i's B projection are hard: given the
genuine raw K_i, it is infeasible to produce a different K'_i with
equal B_i. Ordinary collision resistance suffices. These replace
different things; bare PRF security does not assert that changing its
secret key changes each tag. A bare public reversible B=K cannot
satisfy the joint independent-uniform expansion assumption for a
deterministic G. No particular KDF/XOF instantiation is assumed,
and output expansion is computational, not new entropy.

Use a PRF F with classical transcript inputs and at least lambda
tag-bits (truncate as specified). Include independent canonical
role and domain labels:
  tag = trunc_lambda F_A1(confirm,role1,T,B2)
        xor trunc_lambda F_A2(confirm,role2,T,B1).
  key = F_A1(derive,role1,T,tag)
        xor F_A2(derive,role2,T,tag).
The sender transmits (T,tag) and uses key; the receiver obtains
both raw returns, recomputes and verifies tag before release,
and fails closed on parsing, component rejection or verification
failure. Conditioned on both correct raw returns, the identical
values give exact correctness; probabilistic component decapsulation
failure must be separately budgeted. The compared two-directional
baseline would transmit the two truncations separately and require
both matches with the same cross dependencies. Most key derivation
and wire format here are generic known combiner practice.

The derive input includes tag, not just T. This is essential
for the simple separation argument: the game may allow an
alternate tag on the same public T, and even a valid alternate
check never accesses the challenge derive point. Exclusion applies
to the canonical T/tag values, not a literal outer frame.

## Healthy-arm hybrids and exact adaptive accounting

Index the good arm h and the opposite bad arm b. Independently
generate the opposite KEM locally. In the branch requiring h
to stay healthy, terminate a simulation if h is declared bad
and set the branch score to zero. This is only a simulator rule;
the definition of the game remains transcript-adaptive. For
likelihood distances use the following notation per branch:
epsilon_h = delta_DFR,1 + delta_DFR,2 + epsilon_KEM,h + epsilon_G,h + epsilon_PRF,h,
where the usual max single-game distinguisher advantages are
absolute output-one probability differences at the resulting query
counts, and the DFR terms account for replacing both genuine
sender/receiver challenge raw values by equal values in the analysis.
These are conservatively charged per branch; for the opposite arm the
local simulator can directly check/force the genuine same return.

1. Use the component challenger to choose c_h* and its raw
   challenge key. On all calls using c_h* in that healthy role,
   use that supplied raw key rather than raw decapsulation.
   When real this is the actual behavior except the charged DFR terms.
   For the opposite challenge component use the genuine sender raw
   on unmodified-return calls, again charging its DFR.
   Every other healthy ciphertext can be delegated (or rejected
   by a public parser). The opposite sk and all permitted
   extraction/substitution behavior are locally known. Switch
   supplied healthy raw key with fresh independent uniform,
   costing its component IND-CCA advantage. This step forbids
   a healthy raw-key oracle on c_h* under arbitrary alternate
   scopes. Ordinary combined outputs on varied contexts are
   simulated, not forbidden. Public record layout is fixed in
   this hybrid, so changes to control choices arising from
   simulated outputs are simply part of the distinguisher.
2. At those designated healthy slots, replace G_h of the
   uniform raw with independent uniform A_h,B_h. No selected
   operation in this branch needs the underlying hidden raw.
   Costs one joint-expansion advantage. Other decapsulated raw
   values, including whatever the bad side chooses, are processed
   normally. No independence assumption between adaptive bad
   choices and all already released public replies is made.
3. Replace both labeled PRF domains of that designated slot by
   the same ideal random function over their disjoint inputs,
   at PRF cost. The simulator knows B_h and can compute the
   opposite term F_Ab(...,B_h) for arbitrary explicit bad keys.
   This is why a naive cross-dependence on the full healthy
   raw secret would not give this simple embedding. Every
   other locally supplied key computation is executable as
   public code; they need not be assumed uniformly random.

For Conf the healthy random-function derive cell of (T*,tag*)
is never queried by a permissible release, and tag equality
checks use the other domain. Thus the challenge xor key is
independent uniform after all observable adaptive processing.
For exact no-guess notation, partition the real transcript by
which healthy survivor implies the selected bad arm, assigning
no declaration by any fixed default. In the game with random
challenge bit beta let branch score be
  1[branch_h] (1[guess=beta] - 1/2).
It lies in [-1/2,1/2], so adding 1/2 and emitting a Bernoulli
bit realizes it as an ordinary distinguisher. The branch can
safely be dropped on seeing its healthy arm declared bad.
This score has expectation zero in that branch's final ideal
hybrid even if selection depends on Test. Summing signed
scores and applying absolute triangle yields
  |Pr[correct]-1/2| <= sum_h epsilon_h.
No assumption that the two different hybrid branch
probabilities are the same is used. Using the convention
2*Pr[correct]-1 would multiply the final bound by two.

For Confirm, first account for a bad-side B collision with
the genuine key, at overall probability epsilon_B in the real
game; on first such relevant collision abort for the remaining
noncollision analysis. A reduction generates the honest record and monitors
explicit bad candidates to obtain any observed collision.
Without it, every wrong substitution changes B_b and hence
the healthy (confirm,role,T*,B_b') point. The genuine public
tag determines at most the genuine cell (mixed with an
opposite-side value); the new cells have no earlier exposure.
For the same T*, normal correct-return tag checks use only
the genuine cell; all other calls at a different T, role or
derive domain do not read these shifted cells. Every possibly
informative shifted-cell use at T*, even via changed tags,
is counted as an equality trial. Condition on the branch
declaration/history before the first such trial. In the
all-reject execution path the adaptive choice of points and
guesses does not depend on any unknown shifted cell; every
first successful trial must agree with a corresponding
guess along that path. The union bound gives
  p0=min(1,q*2^-lambda).
This allows repeated points and changed guesses, and needs
no independence of failed guesses in the actual path. For a
fixed authentic tag with distinct wrong-binding inputs never
queried previously and one comparison each, the sharper
ideal probability is 1-(1-2^-lambda)^q.

To avoid a redundant two-branch factor in p0, for each
branch with an actual declaration use score
  1[branch_h](1[noncollision false acceptance]-p0).
No declaration gives score zero. Each branch probability is
measured in its *own* simulation, and each ideal expectation
is <=0 by the conditional bound after declaration. The score
is in [-p0,1-p0]; adding p0 again gives a valid Bernoulli
distinguisher, so transferring the hybrids costs at most
epsilon_h. Sum and include the separate real collision event:
  Pr[false acceptance] <= p0 + epsilon_B + sum_h epsilon_h.
This bound is for at most q charged session-local checks,
not a long-run uncounted CCA client. Any crossing policy
call that emits true healthy values, query-by-query operations
of a different threshold interface, or out-of-band key-bearing
artifacts require their own analysis. This is a calculation
of one tag's assurance, not an immutable no-wrong-output
guarantee against arbitrary receiver behavior.

## Matched bytes and primary boundary

One common tag replaces two directional tags in the specific
matched cross-check comparator, without reducing the number
of KEM or PRF operations. With two 1088-byte component
ciphertexts (illustrative ML-KEM-768 sizes, no assumption
diversity when the same algorithm is used twice), a 16-byte
tag gives 2192 vs 2208 ciphertext/confirmation bytes before
headers. A purely arithmetic 1120-byte component pair
would give 1136 vs 1152; neither is X-Wing's actual format.
At q=2^20 the information-theoretic contribution of a
128-bit tag is 2^-108, not 2^-128; obtaining <=2^-128 from
that term alone needs >=148 tag bits (19 whole bytes if
byte-aligned). A full split-key primitive that is already
strong for varying other key values at the same transcript
could also implement one common tag, so no universally
optimal tag-size, lower bandwidth than X-Wing, or priority
claim is made.

* Giacon–Heuer–Poettering
  https://eprint.iacr.org/2018/024 and Don–Fehr–Huang
  https://arxiv.org/pdf/2206.08132 §4.1 supply ordinary
  split-key PRF combiner security. Their stated skPRF
  game uses a fresh public input x per query, even
  though other keys are chosen by the adversary, whereas
  this wrong-return test holds the authentic public T
  fixed and varies the bad raw result. Ordinary independent
  per-arm tag PRFs can ignore a component's payload-derive
  portion and still satisfy their own key security, so
  local PRF notion alone does not entail this joint check.
  Millerjord–Stebila–Steckel
  https://csrc.nist.gov/csrc/media/Events/2025/workshop-on-guidance-for-kems/documents/papers/split-key-prfs-paper.pdf
  considers separately defined standalone decapsulation
  exposures; no comparable allowance is claimed here.
* IETF hybrid framework
  https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-hybrid-kems-12
  and X-Wing draft
  https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/
  specify distinct generic/efficient composite wire formats
  and component assumptions. X-Wing's 1120 bytes and ordinary
  combined-key security are not this faulty-return contract.
* NIST FIPS 203 Table 3
  https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf gives
  ML-KEM-768 ciphertext 1088 B and key output 32 B. NIST
  SP 800-227 §4.4
  https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-227.pdf
  specifies KEM key-confirmation guidance and dedicated MAC
  keys; §4.6 addresses composites. RFC 9771
  https://www.rfc-editor.org/rfc/rfc9771 documents independent
  notions of key/full commitment in AEAD; no AEAD robustness
  theorem or validated MAC/KDF instance follows here. This
  proof need not make the particular single-PRF labeled
  output computation compliant with NIST key-purpose rules.

Python checks 625 unambiguous synthetic tuples, a conditional
fresh-cell probability, a transformation test for distinct
tag-indexed derive cells (and a failure control without tag
binding). Lean 4.27.0 checks only payload/bit and toy
arithmetic, not the reductions. No production claim.
