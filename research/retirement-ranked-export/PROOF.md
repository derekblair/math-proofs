# Adaptive rank-sealed export batches on unary retirement graphs

## Scope

This is a conditional composition, not a new KEM or encryption
algorithm. Use the authenticated, immutable static unary-wrap
retirement graph and single-key QPRF idealization from the prior
adaptive-shield proof (archive SHA-256
3717ce6b3da3f228ea22ecedabab2639ed45b7689c6307236d76c0ab20cf5692).
Restore the same clean enrollment, authenticated public routing,
no rollback, atomic erasure, no secret issuer, and honest handle
replay. At most one free arc enters a seed vertex; all paid rows
are authentic immutable masked records. No XOR-generated
authenticity is asserted. Adversarial classical calls (chosen
adaptively by a QPT algorithm) are object-key-only and selected
quiescent snapshots. No chosen-ciphertext, runtime key-equality,
known-plaintext verifier or side-channel oracle is supplied.

For each vertex create a public declared list of export basis
cells. The list is fixed before enrollment. A cell (v,l) is a
domain-separated output of the QPRF under v's seed, using a
unique canonical enrollment/version, source, type=EXPORT-BASIS,
and cell-number label. All such labels differ from every Free
and Paid label. Interpret lambda-bit outputs as elements of a
fixed field of size 2^lambda. The basis cells are defined
deterministically from the seed and need not reside persistently.
A byte representation, field encoding and matrices are fixed
before setup, not keyed or chosen from secret feedback.

A fixed public row c_j defines object key K_j=c_j Z, with Z
the concatenated vector of all basis cells. In the explicit
construction below a nonzero row block means a mandatory
contributor lane. A trusted Open requires authorization and
all needed contributors reachable in the authorized current
state, and returns only K_j, without basis materials or
per-lane contributions. An Open directed into an isolated
sealed consumer that reveals nothing is not an exposure;
a visible Open counts even when legally authorized.

## Adaptive experiment and exact rank boundary

Classical calls may interleave Retire, allowed Snapshot, visible
Open, and Test. Test may select multiple distinct public object
IDs adaptively, one at a time, returning their ordinary keys
in world 1 and independent uniform field values in world 0.
All used test IDs and visible opened rows are logged. The
adversary chooses its final bit. Record cumulative exposed raw
seed identities E, including all times. Let A(E) be the
vertices not reachable from E. Their exported cells are the
columns inaccessible by derivation from the archive. A(E)
is ancestor-closed. Write O for the visible opened rows, T
for the tested rows, and M|I for restriction to columns of
seed vertices in I. The exact nondegeneracy condition is

    rank([O;T]|A(E)) - rank(O|A(E)) = number of tested IDs.

Any malformed, repeated Test, budget-invalid or rank-degenerate
run has independent fair score. Do not condition advantage on
an admissible transcript. Once rank independence is lost it
cannot be recovered: more raw exposures remove columns, and more
opens add nuisance rows. A dependence among a nonzero combination
of already tested rows persists even with additional tests.
Treating invalid actions as a fair abort before the corresponding
answer gives the same scored game. Prerequisites such as testing
only retired objects are public checks.

There is an exact algebraic converse, even for deterministic
nonrandom basis cells. For any fixed nonzero dependence between
tested rows modulo opened rows on A(E), the corresponding
nonzero linear functional of the actual tested keys is
determined by the visible opened keys and the reachable cells,
which are computable from the archive. In particular such a
FIXED pattern cannot provide joint independent uniform tests:
on the real vector the relation always holds; on independent
uniform tests, with the fixed open/exposure pattern, it holds
with probability 1/|field|. The probability statement is not
asserted conditionally on adaptively chosen invalid transcripts.

## Reduction: ancestor-closed rank shields

Choose an efficiently samplable shield I independent of setup and
transcript, with I ancestor-closed. It is compatible at completion
if I misses E and the same full rank-increment criterion holds
on I. It then certifies admissibility on A(E), since I is
ancestor-closed and missed by E, so I is contained in A(E).
At each prefix, a violating exposure or a rank defect on I may
abort fair: neither can recover in a transcript compatible with I.
As in the prior wrapper, replace each source function in I in
topological order. The unknown seed at the switched vertex is
a uniform initial root or a free cell of an earlier randomized
source; incoming paid rows are already independent public masks,
and the simulator uses canonical seed handles for honest route
replay without exposing unknown key values. Basis labels are
separate from child and pad labels, so the final shield hybrid
has independently uniform I cells even conditioned on ALL
non-I cells, public rows, and allowable raw responses. Any
bitwise collisions of sampled lambda-bit strings are already
covered by the single-key reduction; real functions agree
automatically on equal raw values and the simulator never tests
equality of unknown handles. See the prior proof's exact
same-key oracle and domain argument.

Condition on all non-I cells, the non-export randomness, and any
classical adversary history up to the next query (its quantum
workspace depends only on delivered messages and its own state;
you can use the same quantum channel on equal transcript laws).
Subtract non-I contributions from every returned key. In the
shield ideal experiment the I vector starts uniform. Old opened
rows impose the known linear affine constraints. In world 1
the tested rows are additional constraints from actual linear
evaluations. In world 0 they are independent externally sampled
coordinates. Induct over adaptive calls, aborting before an answer
that breaks rank:

* A next Test adds a row independent modulo the previous opened
  and tested rows, so its real value is independent fresh uniform.
* A next Open either lies in the span of earlier Open rows on I
  and is determined by those rows and the fixed outside
  contributions; or it is independent from the previous opened
  and tested rows. Indeed if an Open not in the opened span can
  be expressed also using tested rows, adding it would destroy
  independence modulo opens. In the independent case its value
  is fresh uniform in both worlds.
* Raw snapshots allowed by the shield reveal only material
  outside I and do not impose an I constraint. Public legal
  action and abort decisions depend only on the same classical
  history plus public ranks and exposed identities.

Thus final shielded distributions have identical scored
transcripts in the two worlds, even if earlier tests influence
later targets, retirements, and visible Opens. There is no need
to assume that the final matrices were selected independently
of returned values; the prefix argument is what justifies it.

For a complete admissible transcript H let q(H) be the probability
a sampled shield is compatible. If q(H)>=beta>0 everywhere and
one can compute q(H) or the exact thinning decision efficiently,
accept compatible runs with independent probability beta/q(H) at
completion, else fair score. Every fixed base admissible transcript
then has exactly beta effective acceptance under independent
shield sampling in BOTH worlds. Hence, with a common per-vertex
QPRF advantage bound epsilon at matched resources,

    Adv <= 2 epsilon E_I[|I|]/beta.

The same conclusion holds with the sum of per-switch advantages
inside the expectation. All comparisons here use this concrete
advantage accounting, not a blanket claim of aggregate KEM
CCA or faster actual implementation.

## Vandermonde construction and exact local basis count

Fix t visible opens and u>=1 distinct tests as lifetime caps of this
enrollment; use d=t+u. Distinct catalogue IDs are mapped injectively
to field elements a_j (catalogue size at most 2^lambda). At each
contributing source use exactly d basis cells. The row for object
j assigns (1,a_j,...,a_j^(d-1)) on its mandatory lanes and zero
elsewhere. Equivalently evaluate each lane's secret degree-(d-1)
polynomial at a_j and sum the values from the mandatory lanes.
The row's exact authority is the signed/public lane set; exposing
a contribution itself is disallowed by the object-key-only game.
Captures of different required lanes at different times accumulate;
simultaneous-live privacy cannot replace the cumulative rule.

If each tested object still has at least one required lane in a
shield, its tests are independent modulo opened rows on that
shield, regardless of which tests use which hidden lanes. To
prove it, suppose a relation uses some nonzero coefficient of
a tested row j. Choose a hidden source mandatory for that j.
In its coordinates all nonzero contributions come from at most
t+u distinct object IDs, and their Vandermonde rows are linearly
independent. Thus j's coefficient must be zero, a contradiction.

This makes d=t+u an exact optimal linear basis dimension for
one lane when the model must support a catalogue of at least
t+u IDs and tolerate every fixed choice of t visible opens and
u other tests with that lane as the sole hidden contributor and
other lanes' cells already known. All d selected one-lane rows
must be independent: if they are dependent, choose u tested
indices including an index with nonzero coefficient of a
dependence, and put the remaining t among opens. The rank
increment is deficient. The optimality is only for this
linear reusable-basis architecture or for entropy of truly
independent field cells, not a lower bound on seed-bit count
or on arbitrary cryptographic evaluation algorithms.

For an explicit exposure-sensitive cover in the shared-ancestor
star, never expose the L common ancestors and allow at most f
terminal lane seeds cumulatively exposed. Draw all common
ancestors plus each leaf independently with probability p.
On a given admissible transcript choose one hidden mandatory
lane per test; at most u distinct lanes suffice. Including
these and avoiding exposed leaves gives witness probability at
least p^u(1-p)^f, maximized at p=u/(u+f) for f>0 (p=1 if
f=0). For this Vandermonde rule compatibility is exactly the
event that each tested ID has at least one included mandatory
lane and no exposed seed is included. If an ID has none,
its restricted row vanishes. Efficient exact q can be computed
by inclusion-exclusion over at most u missing-lane events for
constant u (or whenever that enumeration is feasible); without
efficient q, use an explicit finite family with canonical
compatible-choice selection as in the prior shield construction,
not an assumed efficient exponential count. No extra hypothesis
of fixed target lane or fixed exposure schedule is introduced.

## Matched comparison to ML-KEM plus a retirement layer

Compare with the same independently provisioned lanes and
authentic retirement graph, unchanged admission and erasure.
A single-source export in this architecture exposes the
target whenever that source's raw seed is captured.
The multi-lane AND model protects against a proper subset of
mandatory lane exposures, unless the logged openings already
cause a rank relation. This is a role/compartment boundary,
not resistance to physical device compromise or malicious
ciphertexts. The ordinary AND comparator using one independent
label per object/lane incidence already gives this isolation
without the bounded-opens assumption. The change proved here
is fewer QPRF calls for a matched *bounded-visible-output*
batch, with exact weakened guarantee characterized by rank.

For one example use eight separately provisioned lanes and
512 objects each using two lanes, with each lane used 128
times. Let at most seven other visible opens and one test be
permitted for the privacy theorem. Evaluate the batch only
inside a trusted sealed consumer not exporting data computed
under those keys. The independent-label AND comparator
needs 1,024 QPRF calls; the basis scheme needs 8*8=64
calls, plus 7,168 field multiplications (Horner), the
associated field additions and lane aggregation, and up to
8*8*32=2,048 extra temporary scratch bytes if all cells are
held at a time. It can keep fewer by processing lanes
serially and appropriately accumulating outputs; no lower
transient space or net wall-clock gain is claimed. The result
does not apply to releasing all 512 keys together to an
untrusted agent or setting a fresh counter despite retained
old openings. For an isolated single opening, independent
labels may be faster.

Both variants may use ML-KEM-768 within a separately
authenticated provisioning channel. Eight 1,088-byte
standard ciphertexts contribute the same 8,704 bytes to
both; if all eight 1,184-byte encapsulation keys also
must be sent, both have 18,176 bytes on these components.
Signatures, metadata, graph rows, exact key transport,
and authentication remain separate. Provisioning must
establish the independent seed secrecy the theorem assumes;
simply keeping an exposed decapsulation secret capable of
replaying old capsules is not a trusted clean erasure
boundary. There is no claim that the 32-byte shared secret
or KEM encapsulation itself is faster, stronger, or
modified. We do not model a known-plaintext or ciphertext
validation oracle under challenged exports.

## Prior and finite control

Vandermonde independence and polynomial interpolation are
classical; see [Shamir's original polynomial secret sharing](https://dspace.mit.edu/entities/publication/91c51bfc-5678-409c-80c5-44ce8fcdbadf).
The cryptographic access layer is related to
[Crampton et al., strong key-indistinguishability access control](https://arxiv.org/abs/1410.5567).
See [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) Table 3
for byte sizes and [NIST SP 800-108](https://csrc.nist.gov/pubs/sp/800/108/r1/upd1/final)
for standard PRF-based derivation context. Quantified result
here is the scoped rank criterion and its adaptive shield
composition with a matched bounded-output batching example.
No priority or generic primitive claim.

Replay `set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
Exact finite distributions exercise adaptive rank rejection
and a forbidden exposure; these are not cryptographic tests.
