# Sparse cross-confirmation under separate faulty and leaked component budgets

This is a conditional guard around an ideal multi-component KEM API,
not a new encryption primitive, implementation or NIST claim.

## Contract and exact graph threshold

There are n independently generated and independently encapsulated
components. A designated authentic honest-sender record has a fixed
canonical public transcript T0 containing ordered role/algorithm IDs,
all recipient public keys and component ciphertexts, scope/epoch and
context, and a fixed guard dependency graph. External origin trust is
separate. The release parser injectively encodes semantic values to
avoid aliasing; a variable signature or transport header does not
change the canonical (T,tag) identifier.

At most f component identities can have their returned raw key changed
and at most ell identities can have their decapsulation secrets
exposed, cumulatively for this session. These sets may overlap or be
disjoint and declarations can be chosen adaptively. Before a new
substitution its identity is declared faulty. A declared faulty module
may know **its own authentic target-record raw return and all local
derived values**, as a compromised component worker would; this is
not long-term exposure unless separately declared leaked. The model
does not disclose the raw return, private keys, or intermediate PRF
cells of any remaining healthy arm. The narrower model of blind
substitutions with no access to the authentic raw is a separate
qualification for the necessity statement. Cross-arm extraction
through runtime instrumentation, dual authorization implementations,
coherent oracle queries, cryptanalytic compromise of additional arms,
and leaking combiner records through unrelated APIs are not covered.

Directed edge h->i (h != i) means guard h's confirmation input contains
the binding string of i. There are no duplicate edges and self-dependency
is not counted. Put H=[n] minus (F union L), the genuinely unexposed
and unmodified workers. For universal coverage we require:
  for all allowed F,L and every i in F, some h in H has h->i.
This is the exact combinatorial condition for this architecture
to certify all nonempty changed sets, since singleton changes are
allowed. For f>=1 it is equivalent to
  indegree(i) >= f+ell for every i.
Indeed F already contains i, so at most f-1 other neighbors can be
removed by F and at most ell by L. Conversely if indegree<=f+ell-1,
place i and up to f-1 of its neighbors in F and the rest in L.
No graph meets it if f+ell>=n. When 1<=f and f+ell<n, the
minimum n(f+ell) edges is attained by a directed cyclic graph with
edges h->h+j mod n for j=1..f+ell. If f=0, the wrong-return graph
need is vacuous; plain confidentiality still needs a surviving arm.
When operational rules disallow some F,L pairs, use the literal
coverage predicate, not this unrestricted-budget degree formula.

## One tag and the healthy-arm hybrids

G maps each raw K_i to (A_i,B_i). As in the two-arm result, need
joint pseudorandom expansion from independent uniform raw to
independent uniform (A_i,B_i), and computational collision binding
of B against a candidate changed raw with the same binding. These
are distinct assumptions; no production KDF candidate is claimed.
Each component that may be the healthy survivor must be IND-CCA
for the declared class; a classical component already broken by
a quantum adversary has to count as unavailable. Assume standard
keywise PRF security with classical oracle queries and that
adversarial computation class, without a related-key or coherent
query assertion.

For each i, compute
   V_i = trunc_lambda(F_Ai(confirm,role_i,T,ordered neighbors' B values)).
Send one lambda-bit tag, the XOR of all V_i. After recomputing and
verifying the tag, derive the released key as XOR over i of
   F_Ai(derive,role_i,T,tag) xor W_i(B_i),
where W_i is a fixed public function into the output length (zero
is fine). Distinct domain encodings and the tag in the derive input
are important. In particular a different tag on the same T cannot
access the challenge derive point. No promise of progress under
arbitrary faults; honest identical component returns pass exactly
and agree, except ordinary component correctness errors. A raw-key
change with accidental identical combined output is not a wrong
derived release, but the raw-change check is bounded below anyway.

Conf game: single honest Test key versus fresh uniform, optionally
arbitrary nonchallenge combined decapsulation, with classical queries
after Test. No raw healthy component decryption of its challenge
ciphertext, even under another scope; semantic challenge (T0,tag0)
is always refused by key output, although a status-only check is
permitted. Guess the final survivor via deterministic partition.
For a particular h, abort that simulator if h is ever declared
faulty or leaked. Independently generate other component KEMs.
On a healthy-role query with c_h* use the component challenge key,
otherwise use the component decapsulation oracle (or fixed public
parsing rejection). Move to uniform raw, then G expansion to
independent A_h,B_h, then both separated F domains for that slot
to an ideal random function. Compound auth inputs of other arms
may include B_h, which the simulator knows. Known, adaptive
other-key computations are executed normally. The proof does
not assume separate guards' actual exposed values are random.
Correctness failures matching sender versus replayed honest
receiver raw values for designated challenge components are
charged conservatively, even when unmodified off-arm actual raw
values differed. Put eps_h = sum of these correctness errors
plus the one-KEM, G and PRF advantages for this branch.

In the fully hybridized branch, the healthy derivation cell for
exact (T0,tag0) is never an allowed key-output point, and differs
from every auth cell. Any other value of T or tag gives another
derive point; the trusted combiner has no other output path for
the exact challenge. The distinguishability score in branch h
is 1_Eh times (1_correct - 1/2), with E_h the final selected
survivor and deterministic default for any no-declaration cases.
Each ideal score has expected zero, regardless of adaptive
branch selection; adding 1/2 makes it a Bernoulli score in
[0,1]. Summing real signed expectations gives
  |Pr[correct]-1/2| <= sum_h eps_h.
This is a single challenge with ideal encapsulation conditions,
not a theorem admitting both independent cryptanalytic and
software compromise of every survivor.

## Wrong-return integrity without a factor n on the guessing term

Confirm: test a distinct raw substitution on the authentic record.
For robustness include in the trial count q **all** equality comparators
at the same T0 with at least one changed raw return, including checks
with a changed public tag routed through another permitted interface.
The separately wrapped no-output policy still holds for exact
(T0,tag0). Auth outcome only one bit (or release after an allowed
successful check); no individual guard intermediate may escape.
A query with genuinely unchanged raw keys uses only genuine points,
even if attempted with a different tag. Other valid computations at
different T cannot read the shifted cells at T0. Abort the analysis
at the first changed-raw vs genuine binding collision; in the real
world charge its probability eps_B once using the assumed binding
game with honest generated reference raws and monitored explicit
other raw values. This addresses changes relative to the genuine
binding; it is not necessary to assume two non-genuine candidates
have distinct B.

At any counted query let S be its nonempty altered-raw set, so
S is inside the current declared faulty set. Attribute it to a
canonical healthy arm h with an edge into S. Coverage guarantees
such an arm, including after prior leaks. Outside the collision
event, its ordered neighbor tuple changes and hence its auth
function input is not its genuine auth point for T0. Which h
is attributed can change with each query. For each h consider a
normal and a forced-reject experiment, both aborting when h is
declared faulty or leaked. The latter makes **every** counted
wrong-key trial at T0 reject (irrespective of h attribution),
and counts N_h, the trials attributed to h before termination.
The simulator can recognize a swap on any of the known off-arm
raw values; a swap on h would have terminated it already. This
knowledge is only for the proof's synthetic comparison runs; the
actual guard recomputes the tag rather than knowing a reference raw.

In the h-random-function hybrid, couple normal and force through
the first wrong-key pass or abort. Until then their observable
history is identical. Conditional on the complete force trace,
no equality outcome on any shifted cell of h is disclosed;
the genuine cell can be used but remains different, other
domain labels and other T are independent, and h's internals
do not leak along this pre-abort trace. Even if one shifted
cell was used in a trial attributed to a different arm earlier,
its equality result was forced reject in this trace.
Thus any candidate first successful trial attributed to h is
an equality guess against a uniform lambda-bit hidden cell.
If another arm's known tag term adapts to exposed *other*
cells or leak decisions, that is already part of the force
trace and does not disclose this h cell. This reasoning does
not cover an already disclosed shifted h cell or malformed
context aliasing. A union bound, rather than requiring that
all trial guesses are independent, gives
  p_h^ideal <= 2^(-lambda) E_ideal[N_h],
where p_h is probability that the first valid noncollision
wrong pass is attributed to h. Fault and exposure declarations may depend on earlier protocol replies.

Let gamma=q*2^(-lambda), q>0; if gamma>=1 the guessing bound
is trivially capped by 1. Transfer the centered score
  p_h - gamma E[N_h]/q
from real to ideal using the same primitive advantage bound
eps_h. An explicit Bernoulli reduction chooses the normal run
with probability 1/(1+gamma) and outputs the branch's first-pass
indicator; otherwise runs the forced experiment and outputs a
bit of mean 1-N_h/q. Its mean is the centered score divided by
1+gamma plus a fixed constant, so the transfer costs at most
(1+gamma)eps_h with the matching maximum query count; it does
not run the adversary twice within a single hybrid challenge.
Strict exact reductions can instead use dyadic mixtures or
arbitrarily precise finite sampling. Normal first-pass events
are disjoint in the real run, and in the common real force
experiment all N_h sum to at most q. Stopping a branch upon
declaring h unavailable does not discard any later h
attributions, because declared capabilities never shrink.
Therefore
  Pr[wrong-key pass] <= gamma + eps_B + (1+gamma) sum_h eps_h.
There is no n factor on gamma. Distinguishing/DFR terms do
add by arm, and hitting a conflicting hidden assumption may
make the practical bound weak. No claim that XOR parity remains
unpredictable after directly exposing relevant per-guard cells.

## Conditional necessity under only keywise PRFs/PRG

An uncovered arm does not make **every** implementation
insecure; known-key authenticators can have additional
binding properties. Here is a countermodel showing why
ordinary keywise PRFs and B binding do not imply security
in this graph architecture without coverage in the declared
unblinded fault model.

Use raw keys (s,z) with independent z a vector over a large
finite field Q0. Choose G_0(s)=(A(s),B0(s)) with the above
joint pseudorandomness and B0 binding, and set
  G(s,z)=(A(s), B0(s) concatenated with z).
The assumptions remain valid: independent uniform z preserves
joint pseudorandomness, and a binding collision needs equal z
and a collision in B0 on distinct seeds. Increasing the
auxiliary key/input dimensions is allowed in this conditional
abstract countermodel; it is not a fixed 32-byte KEM claim.

Define the auth F_A to use an independent keyed dot-product
compressor on the canonical sequence of neighbor B field
coordinates, then a base PRF on (domain,role,T,compression).
A contains the base PRF key and the random compressor weights;
derive is base PRF on its own distinct inputs without the
compressor. For independent uniform A, this is a standard
keywise PRF under classical queries, up to base PRF advantage
plus binom(u,2)/|Q0| for u queries. Proof: replace base by
random; in a collision-free simulated public random-answer
trace for distinct original inputs, the hidden compressor is
still independent of chosen inputs, and each nonidentical pair
under the same (domain,role,T) collides with probability
1/|Q0| by the uniform linear coefficient. Exact duplicate
inputs intentionally reuse replies. Use a union bound over the
forced fresh-answer trace. With quantum computation but
classical inputs, only those classical choices and outcomes
drive this collision bound. It is not a coherent-query PRF
proof and has no assumption of known-key collision resistance.

If i is changed and no h->i is healthy, every inbound checker
is known: leaked keys reveal its authentic decap raw, or a
faulty module sees its own reference raw before substitution.
The targeted faulty worker likewise knows its genuine s,z
(or its fault circuit is allowed to transform that genuine raw).
Change only z_i by a nonzero vector in the kernel of all
inbound dot-product coefficients on that component's z block.
A sufficiently long z block (more dimensions than inbound
checks) has such a vector. All inbound compressed inputs
are unchanged, own A_i is unchanged, no self-edge exists,
outbound inputs of i are unchanged, and every auth term stays
identical to its authentic value. B binding is not defeated
because z_i did change. Set W_i to XOR the injective encoding
of its z block into the key output, using a sufficiently
long output. For this counterexample, the own unchanged
A_i and (T0,tag0) give an unchanged derive PRF term, while
the mask W_i is different; remaining derivation terms are
unchanged as well. Thus a changed raw is accepted and even
the combined key differs. This is an assumption separation
on a synthetic family, not a technique against any cipher or
a proof of minimum dependency edges for the blind fault
model. One may use W=0 to demonstrate just wrong-raw
acceptance, possibly with the same combined output.

## Communication, comparison, and verification scope

For n=8,f=2,ell=1 the exact dependency minimum is 24 arcs,
compared with 56 for all-to-all. One 128-bit XOR tag is 16
bytes, versus 128 bytes for the natural eight separate
directional tags at the same per-healthy-check tag size.
No saving in number of component calls/PRFs, and this is
not an optimality claim over different architectures or
against any existing robust uncompressed baseline. Graph
arcs are distinct operand dependencies; if naively sent
to distributed guards, one B copy per edge gives that
copy count, but nothing here proves a physical link/round
lower bound, safe distributed trust split, or excludes
multicast. The actual proof uses a trusted combiner.

Primary comparisons: Giacon–Heuer–Poettering,
https://eprint.iacr.org/2018/024, supplies the generic
split-key combiner strategy; Don–Fehr–Huang,
https://arxiv.org/pdf/2206.08132 §4.1, states the distinct
public-nonce split-key game, unlike changed returns for a
fixed authentic transcript. Carter–Wegman
https://doi.org/10.1016/0022-0000(79)90044-8 supplies
universal hash provenance. NIST SP 800-227
https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-227.pdf
§4.4 and §4.6 concern key confirmation and composite KEMs;
FIPS 203 https://csrc.nist.gov/pubs/fips/203/final gives
standard ML-KEM, not this component-worker supervision
contract. No approved variant or comparison to X-Wing's
ordinary tagless ciphertext size follows.

Python check.py verifies 2,046 exact local coverage
profiles, 256 finite ideal parity traces with changing
attribution and repeated shifted cell, and 19,767 finite
rank/countermodel controls. Lean 4.27.0 SparseCrossConfirm.lean
checks the local arithmetic threshold and example bytes,
not the full probability proof or cryptographic assumptions.
