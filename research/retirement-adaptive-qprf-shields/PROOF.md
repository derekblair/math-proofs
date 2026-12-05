# Adaptive object-key privacy for authenticated unary retirement graphs

## Scope and exact cryptographic model

Fix a public finite DAG, chosen independently of its secrets, in
which at most one free arc enters each seed vertex. Let F be a
length-lambda-output pseudorandom function keyed by a uniformly
sampled lambda-bit string. Assume single-key QPRF security against
quantum polynomial-time distinguishers, even with quantum oracle
access. Known-key evaluations can use the public algorithm. Actual
interactions with the retirement API are classical (including
adaptive output requests and adaptive quiescent snapshots); there
is no coherent/hardware/side-channel access to the custodian.

A trusted clean setup samples independent uniform seeds at vertices
without a free incoming arc, and defines all remaining seeds in
topological order by the PRF applied at their free parent. There is
one immutable public record for each paid arc e=(u,v):

    C_e = S_v XOR F_(S_u)(PaidLabel(e)).

PaidLabel is distinct from every FreeLabel and every ExportLabel.
Use injective canonical encoding of protocol/version, enrollment context, disjoint
type (Free, Paid, Export), source identity, and either the unique
edge ID with destination or the unique object ID. All enrolled
cells under the same source seed use distinct labels. An “object”
has exactly one fixed source seed and one export cell, not a
threshold/combined output. Its only exported key is
F_(S_source)(ExportLabel(object)). Export labels are never used to
produce graph seeds or masks. An honest paid traversal reconstructs
S_v by XOR of C_e with the same source pad.

The entire topology and immutable table are authenticated by a
separate trusted clean-enrollment boundary. The rows are public and
the adversary may keep and inspect them forever; its ability to
modify accepted table bytes is excluded. XOR itself supplies no
authentication. If authentic-table metadata is instantiated outside
this ideal boundary, the simulator must be able to produce its
normal transcript for the sampled table; a pinned digest of a
different honest table is not an available side input. All table authenticity and freshness, authenticated
trusted local routing, atomic erase, integrity of epoch/counter
policy, and no rollback are explicit trusted assumptions. There is
no new post-setup secret issuer, public correlation to the hidden
seeds outside the stated rows, leakage of temporary data, active
ciphertext oracle, or object data encrypted under the challenged
export in this experiment. If transport into clean setup is
needed it may be realized under a separately authenticated channel
with its own security proof; no KEM is used in the theorem.

The host follows the fixed graph. The allowable state transitions
are specified as public vertex sets and legal descendant routes.
Every new resident is reachable from some prior resident, and only
safe live objects are derivable. At a quiescent cut the raw
snapshot response, if authorized by the experiment, contains the
bitstrings of the specified resident seeds, labelled by vertices.
Full snapshots are a special case; selective ones are also modeled.
All runtime decisions and failure flags are functions of topology,
the public table and publicly observable history, not of unknown
raw seeds or their equalities. In particular no debug key digest,
raw wrap plaintext, or hidden equality test is instrumented.
Runtime can be modeled exactly as traversing vertex handles:
for an authentic original table, following any allowed route
gives the same predefined seed at its endpoint. Only the stated
exports and snapshot values of those handles are observable.
This abstraction is used in the proof, not an authenticity claim
for replacing public rows on a live host.

## Online challenge, cumulative exposures, and shields

The adversary receives the public table. It may interact adaptively
with the following classical interface: request legal retirements,
open an authorized object (return its export, not its seed),
or request allowed quiescent snapshots. At one time of its choice
it designates a target object j; receive its real export if b=1,
or one independent uniform lambda-bit string if b=0. It may then
continue interacting. Let E be the cumulative set of raw exposed
vertex identities over the entire transcript. A transcript is
admissible only if j was never opened, and no raw exposed vertex
reaches the seed of j (including that vertex itself). One can add
a public prerequisite that j is retired when challenged. A
forbidden exposure or target open is scored as an independent
fair output at completion, even if it would be invalid only with
respect to the eventually chosen target. A run that never chooses
a valid target is scored the same way. It is equivalent to stop
immediately once the target is known and a disqualifying request
occurs. Do not condition the distinguishing probability on a valid
transcript (the conditioning event can be challenge-dependent).
The advantage is the absolute difference between scored output-one
probabilities for b=1 and b=0.

A shield I is any fixed ancestor-closed set of seed vertices.
Draw I according to a distribution independent of secrets and of
the adversary transcript, using only the fixed graph/policy. A
shield witnesses a terminal transcript (j,E) if it contains the
source of j and misses E. Let q(j,E) be the witness probability
under this distribution. Suppose for every admissible transcript,
q(j,E)>=beta>0, and that the witness probability, or the thinning
below, can be efficiently computed and sampled. Exact rational thinning can use a rejection sampler; truncating it for a strict worst-case time bound adds its separately bounded failure probability. A polynomial finite family
of K shields covering all admissible transcripts always works:
choose uniformly, and either thin using beta=1/K or count only
the canonical first compatible shield at completion.

This lets irregular adaptive exposure be controlled by a cover
of shields rather than a guess of all snapshots. In the special
case of repeated FULL resident snapshots, every later state is
composed of descendants of the first observed state's vertices;
by the unary transition model the later states give no extra
derivability beyond the first. A key reachable at the first full
snapshot cannot become unexposed by subsequently retiring it.
This observation is about static reachability, not post-compromise
security or a refresh theorem. Selective snapshots need the full
cumulative rule and generally do not have this redundancy.

## Fixed-shield topological hybrid

For one chosen I, work on otherwise identical transcripts, but
stop with a fair output if a snapshot intends to reveal an I
seed, or if the chosen target's source is outside I. These stops
exclude only nonwitness transcripts for this I. A target open
still triggers the usual fair treatment. Arbitrary other object
exports may be supplied, including exports at I vertices, before
or after choosing the challenge. Never expose the target export
through its ordinary Open for a scored branch.

Replace the keyed function at each v in I in topological order
by an independent random table of its outgoing typed labels,
including object exports. This is a per-source-handle table, not
a change to the global public PRF used by the adversary at concrete
known keys. At a source already replaced, each public paid row
is equivalently a standalone independent uniform string: its
pad-label cell is sampled independently of every vertex seed
and every other label, and used only in this row. In the trusted
handle replay, routing already resolves the endpoint, so no
later observable operation needs that randomized pad. This
exact distributional rewrite remains true for such rows leading
to either exposed or unexposed destinations, also for repeated
uses of a single authentic arc. The evaluator does not publish
a decrypt/consistency oracle for modified rows.

At the hybrid switching v, its seed is uniformly random in a
root cell or in one free-label cell under a previously
randomized ancestor. The free incoming parent, if any, is
earlier in I. This seed assignment is independent of other
initial/random cells; later actual seed derivations can depend
on it via the supplied oracle. All incoming paid-edge sources
are earlier in I by ancestor closure, and their public records
are now standalone uniforms. Therefore there is no need to
know the challenge PRF's raw key in order to output any record
containing the hidden seed as a nominal plaintext. Its earlier
free-label cell, if present, is also not disclosed or needed
in raw form elsewhere: it is exactly this one vertex's seed.
Use an unknown handle there, and obtain every outgoing
evaluation from the single-key challenger. All nonchallenged
vertex seeds and evaluations are implemented according to the
current hybrid. This is a single-key QPRF reduction, not a KDM
assumption about decryption of adversarially chosen ciphertexts.

Seeds are actual independently sampled lambda-bit values at root
or randomized free cells; no conditioning on distinctness is
necessary. Labels bind source identity even under coincident key
values. A raw equality could be tested by the adversary among
exposed values or by publicly evaluating F at any guessed concrete
key: in the real oracle branch the challenger agrees whenever
the concrete key equals the hidden one because F is deterministic.
In the random branch the switch is precisely the prescribed
per-source table hybrid. The simulator does not branch on
unknown equality; the public API also never does. This reasoning
covers equality without an omitted collision correction under
the specified single-key QPRF experiment. A variant that dedups
runtime seed identities by bitstring equality, or checks equality
with unknown handles as a visible feature, is out of scope.

At the final hybrid all export cells under I are independent
fresh random strings not used in free or paid records. For a
valid one-shot target chosen adaptively among unopened cells,
giving its actual independent cell or a separate independent
uniform string has exactly the same observable transcript law.
Use lazy sampling, and note that target Open or forbidden raw
exposure triggers fair output; subsequent branches depending on
the challenge are allowed. We need no assumption that the choice
of j, expiry, snapshots, or later query count is independent of
the challenge.

## Exact adaptive accounting

For a fixed shield simulate jointly with a final independent
coin of probability beta/q(j,E) on compatible admissible
transcripts; accept the adversary output if it succeeds, and
return a fair coin otherwise. Stop early for incompatibilities
that cannot recover (a target outside I or any raw exposure
inside I). This is exactly the same scored distribution on all
potentially accepted runs as letting the base experiment finish.
The shield is drawn independently of that base experiment, so
for either b every admissible complete base transcript has exact
acceptance probability

    q(j,E) * beta/q(j,E) = beta.

Inadmissible transcripts have fair score. Thus the difference
in mixed shield-game scores is exactly beta times the original
advantage with sign. This is why taking only a lower bound on
success probability without thinning would be insufficient.

For each b and I, its hybrid cost is at most the sum over v in I
of the corresponding QPRF distinguishing advantages epsilon(v,I,b).
Each reduction needs only the appropriate source's distinct
labels, plus polynomial simulation of topology and history.
Take averages over I, use equality of the final hybrid for the
two bits (including acceptance), and triangle inequality:

    Adv <= E_I [sum_(v∈I)(epsilon(v,I,0)+epsilon(v,I,1))] / beta
        <= 2 epsilon E_I|I| / beta

for a common resource-matched bound epsilon. This can also be
read as a randomized reduction: given a uniform bound on
simulation cost, the real/ideal average can be telescoped by
random hybrid choice. For uniform K shields this is
at most 2 epsilon times sum_I |I|, not a factor for the number
of possible exposure histories. A weighted fractional shield
cover with weight w_I per shield (each admissible pair covered
with total weight >=1) gives 2 epsilon sum_I w_I |I| by sampling
proportional to w_I and setting beta=1/sum_I w_I. Efficient
sampling and compatible-weight computation remain assumptions.

## An exposure-sensitive strict reduction improvement

Consider L ancestor vertices common to m terminal seed siblings;
the common ancestors are never raw exposed. Each sibling may
back many export objects. Suppose at most f distinct sibling seed
vertices are ever raw exposed, and a valid target is not among
them. This includes an interface whose first full snapshot holds
only terminal seeds and occurs after all but f slots have retired,
with no earlier snapshot or other raw leak. Draw the shield of all
common ancestors plus each sibling with independent probability
p=1/(f+1). For f>=1 and t<=f cumulative exposed siblings,
q(j,E)=p(1-p)^t>=beta=p(1-p)^f >=1/(e(f+1)).
Expected shield size is L+pm, hence the bound is
at most 2 e(f+1) epsilon (L+pm). For f=1, p=1/2 and beta=1/4,
giving 8 epsilon (L+m/2). By comparison, guessing one of
m distinct target source cones in the same proof gives
2 epsilon m(L+1). The randomized cover wins by an unbounded
factor for fixed f while L/m grows; the assumption is still
single-key QPRF with matched per-source label counts. It is
a reduction-budget improvement, not an encryption-size,
bandwidth, intrinsic security, or performance advantage.
For f=0 take the entire seed graph as one shield.

### Fractional optimum for the symmetric example

For 0<=f<m, the fractional-cover optimum for this particular
shield reduction has a closed finite formula. Symmetrize the
weights over permutations of the m terminals; this preserves
total cost and all witness constraints. Every relevant shield
contains the L common ancestors and some k>=1 terminals; let
W_k be the total weight in this orbit. A uniform k-subset
witnesses any specific admissible target with exactly f exposed
other terminals with probability

    q_k = binom(m-1-f,k-1) / binom(m,k).

For fewer exposed terminals this only increases. Thus the sole
binding constraint on symmetric weights is sum_k W_k q_k >=1,
with total charged reduction cost sum_k W_k (L+k). Remove
useless k with q_k=0. A single orbit is optimal, with cost
min_k (L+k)/q_k and W_k=1/q_k for an optimizing k. This is
an optimum of this reduction bookkeeping, not an adversary
lower bound, achievable distinguishing advantage, or ciphertext
cost. For f=1, q_k=k(m-k)/(m(m-1)). The continuous minimum of
(L+k)/(k(m-k)) has its critical point at
sqrt(L(L+m))-L (L=0 treated by monotonicity); clamp to [1,m-1]
and check its neighboring integers. For larger f the finite
scan uses exact positive integer binomial coefficients.

## Boundary checks, standards and prior work

Repeated use of the same pad cell across epochs is materially
different: for two such records their XOR equals the XOR of the
two wrapped seeds, even under an ideal PRF. In the formal
two-record game, revealing one destination then determines the
other. Thus a no-secret-reuse-or-distinct-label premise is
necessary for the stated row idealization. Similarly, exporting
a derivation seed instead of an independently labelled export,
or revealing a deterministically computed target-key fingerprint,
changes the game and is excluded. These are algebraic scope checks,
not instructions to test a real service.

Strong key indistinguishability, domain-separated derivation,
forward-erasure ideas, and static-to-adaptive lifting all have
substantial prior art. See
[Atallah, Blanton, Fazio and Frikken](https://www-cs.ccny.cuny.edu/~fazio/pubs/tissec09.html),
[Crampton et al.](https://arxiv.org/abs/1410.5567), including their
discussion of Freire et al., and
[De Santis et al.](https://eprint.iacr.org/2014/752);
the specifically scoped contribution here is the fixed authentic
unary paid-row hybrid and exposure-sensitive shield accounting.
No publication-priority claim is made. Compare puncturable
encryption [Green and Miers](https://www.cs.umd.edu/~imiers/pdf/forwardsec.pdf);
the experiment here neither exposes a public encryption interface
nor supports global recovery after compromise. NIST
[SP 800-108 Rev. 1 Update 1](https://csrc.nist.gov/pubs/sp/800/108/r1/upd1/final)
standardizes PRF-based key derivation and includes KMAC. It can
motivate a candidate under the expressly assumed quantum PRF
property; the standard does not establish this composed game.
[NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) and
[SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final) concern
KEMs/provisioning outside the proved immutable table experiment.

The exact finite controls are toy distributions and accounting
checks only, not a cryptographic-strength measurement or
production instantiation. Run
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
