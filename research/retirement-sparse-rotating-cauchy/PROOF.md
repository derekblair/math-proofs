# Sparse rotating-hub exports with deterministic optimal basis count

## Scope

Use the preceding cap-free linear export layer on the fixed unary
retirement graph (cap-free source archive SHA-256
287f0f130b78bd3361a242ec847e15dd71340548be5d61cceb721e9f266c4e0c).
Every stable object key is a declared finite-field row in
domain-separated export basis cells from seed lanes. Setup is
clean and trusted, metadata and immutable paid rows are
authenticated, and retirement/erasure commits atomically without
rollback or fresh secret issuer. Inputs to the authorized Open
API are public object IDs; it returns only the object value,
never lane contributions or basis cells. Test is a key
indistinguishability interface under single-key QPRF assumptions
and classical adaptive calls by a quantum algorithm, not active
ciphertext processing or actual encryption use of the test key.
Raw exposures count all lanes reachable from the union of
snapshotted vertices, wherever captured in the lifecycle.

This packet addresses explicit coefficients. It does not
change the security assumptions, lift the raw capture budget,
improve ML-KEM, or claim a new erasure code. All other visible
Open history is retained (no Open count cap) in the same game.

## Exact construction

Fix ell seed lanes, 0<=f<ell allowed cumulatively raw-exposed
lanes, r=ell-f, and m>=1 desired keys. Choose distinct public
locators a_i in a field of size at least ell (with lambda-bit
cells, use GF(2^lambda)); encode the key's role and enrollment
epoch as before, separately from free and paid records.
Write m=rB+t where 0<=t<r.

A complete stripe selects any f lanes H as hubs; the remaining
r lanes own one object each in that stripe. Each lane has
one distinct PRF basis cell for this stripe (domain includes
lane and stripe), labelled X_i at an owner and Z_h at a hub.
The key of owner i is

    K_i = X_i + sum_(h in H) Z_h / (a_i-a_h).

Thus its mandatory lane set is exactly {i} union H. The row
has one coefficient 1 and precisely f hub coefficients, none
zero. Choose B complete stripes, allowing different hub sets,
and one further stripe with precisely t owners and f hubs
if t>0. The inactive lanes have no cell in that partial stripe.
Partial stripes use the same public locators and formula.
The construction can rotate hub roles deterministically, so
it does not need a globally distinguished hub. Shapes are
genuinely noncomplete whenever some stripe uses at least two
owners, as every mandatory set has f+1<ell (unless f=ell-1).
For f=0 the construction simply gives each active owner its
own cell. For f=1 every nonzero hub coefficient can instead
be 1, and a binary field is enough irrespective of ell.

## Rank and optimality proof

Let F be ANY captured lane set of size <=f. In a stripe,
suppose p owners are gone. At most f-p hubs are gone,
leaving at least p hubs. Consider a vanishing linear
combination of rows after removing captured columns. Each
surviving owner's private cell occurs only in its own row.
It forces that owner's row coefficient to zero. The p
remaining coefficients face the Cauchy submatrix on the
captured owners and ANY p surviving hub columns.

For completeness this square matrix is nonsingular by a
rational-function argument. If a linear combination
g(X)=sum_i c_i/(a_i-X) vanishes at p distinct surviving hub
locators, its numerator after multiplying by prod_i(a_i-X)
has degree at most p-1 and p distinct roots, hence is zero.
Evaluating that numerator at a_i leaves just
c_i prod_(j≠i)(a_j-a_i), with every factor nonzero. So all c_i
vanish. This works in any characteristic. Each stripe has full
row rank after F. Distinct stripes use disjoint export cells,
so the entire catalogue has full row rank after F, with no
assumption about which hub sets are used or which other keys
have been opened. This also explicitly meets the cap-free
Hall constraints: any row subset then has sufficient total
capacity on its surviving support.

The total basis-cell count is D=B ell if t=0, or
D=B ell + f+t if t>0. In either case

    D = m + f ceil(m/(ell-f)).

This is globally optimal for full-rank protection in the
linear reusable-basis model with that total raw capture budget,
including arbitrary assignments d_i of basis counts among lanes:
sort d_i in increasing order. The sum of the r least must be
at least m (capture the f largest). Their largest is at least
ceil(m/r), so the total D is at least the displayed formula.
We allow unused lanes when B=0; if all ell must contribute a
positive cell even in a tiny catalogue, count that separate
convention as a lower bound of ell and add unused dummies
if m<r. Whenever B>=1 all lanes already contribute. This
lower bound counts independent protocol cells in the ideal
rank architecture, not seed entropy or number of PRF calls
of arbitrary non-linear exporters.

Moreover f+1 mandatory lanes per object are necessary for the
same all-object protection after ANY f raw lane captures:
a row of support f or less can have its whole support
captured, giving zero surviving rank. The construction thus
hits both the basis count and the per-object lane support
minimum simultaneously.

## Adaptive shield bound and correctness envelope

For the reconstructibility semantics use the same cumulative
raw reachability policy as in the previous cap-free theorem;
the complete matrix's rank ensures that all-other visible Opens
leave every admissible set of Test rows independent modulo
opened rows. In a general graph, for any captured lane set F
one can take the ancestor-closed union of the uncaptured lanes'
ancestors, as no observed seed can reach any of those lanes.
The admissible shield family must be chosen before the experiment
and its adaptive sampling/thinning costs retained. A more
explicit simple case is the shared-ancestor star: common
ancestors are never raw-exposed and at most f leaves are
raw-exposed cumulatively. Sample an f-subset of export lanes
uniformly to omit, and retain all other lanes and common
ancestors. With t_obs<=f exposed lanes, the exact compatibility
probability is

    q = binom(ell-t_obs,f-t_obs)/binom(ell,f),
    beta = 1/binom(ell,f) <= q.

Any sampled omitted set covering the actual exposure set has
a full-rank remaining catalogue, also for the rotated sparse
supports. Thin by beta/q in both worlds using the prior
prefix-rank proof, giving the same bound
2 epsilon (L+ell-f)/beta for L shared ancestors and common
per-vertex advantage epsilon. All tests may be adaptive and
need not share particular hidden lanes. This does not claim a
better shield loss than the complete simultaneous-rank setup,
or prove privacy after f+1 captures. An archive that exposes a
common ancestor can reach many lanes and may exceed the budget.
No reset of retained outputs or bit-dependent authorization is
part of the model.

## Matched accounting and limits

One complete stripe uses ell PRF cells once. Each object key
uses at most f field multiplications and exactly f additions
with the displayed formula (f=1 uses only one addition with
unit coefficients). The per-object incidence comparator under
the same sparse mandatory policy computes one independent PRF
output per mandatory source, hence (f+1)m total in a full batch.
Both share the same seed provisioning and authentic routing.
A trusted evaluator can stream one stripe at a time using at
most ell temporary basis words and a key/accumulator (plus
ordinary runtime state). This does not reduce the isolated
single-object PRF call count if cells are not cached. A dense
linear layer can also be evaluated via fast multipoint/power
series methods; its naive matrix-entry count is not a lower
bound on its runtime, nor is this a measured runtime win.

Example: 64 lanes, f=4, and 16 complete stripes with disjoint
four-hub sets partitioning the lanes (one unit cell per lane
per stripe). Then m=960, D=1,024, each lane is a hub once
and owner 15 times, and each lane appears in exactly 75
object supports (60 as hub, 15 as owner). Exact counts:

* 1,024 basis PRF calls versus 4,800 for matched sparse
  per-incidence independent labels, a factor 4.6875.
* At most 3,840 field multiplications and 3,840 additions for the
  batch. Dense complete raw matrix evaluation with the same D
  has 983,040 entries, but complete mandatory authority is a
  different policy, and dense arithmetic can be accelerated.
* At 32-byte field words, 2,048 B of temporary stripe basis
  storage (or 32,768 B for a whole-catalogue cache), plus
  accumulator, public metadata and existing resident seeds.
  Only 64 distinct public locators are needed; use canonical
  distinct field representations of lane numbers if the
  agreed field representation allows. Compute Cauchy values
  on demand, use at most 3,840 precomputed public coefficients
  in this example (or 2,016 up to the sign symmetry), or
  batch-invert public denominators. Charge such preprocessing
  and metadata separately.
* 64 ML-KEM-768 ciphertexts, if the same independently
  authenticated provisioning is used, contribute the same
  69,632 bytes to both designs (145,408 with all corresponding
  encapsulation keys sent), excluding signatures/routing
  or certificate metadata. No new transport byte claim or
  assumption that the KEM step alone supplies erasure/auth.

Primary coding context: systematic Cauchy MDS is classical; see
[Plank and Xu, Optimizing Cauchy Reed-Solomon Codes](https://web.eecs.utk.edu/~jplank/plank/papers/NCA-2006.html)
and the primary support-constrained general setting
[Lovett, Sparse MDS Matrices over Small Fields](https://epubs.siam.org/doi/10.1137/20M1323345).
[Balanced Reed-Solomon codes](https://authors.library.caltech.edu/records/err9w-zh687)
concern explicit sparsity/balance in coding. The scoped use here
is rotation of systematic/hub roles to specify noncomplete
mandatory access sets, with exact seed-basis and authority
bounds plus adaptive privacy inherited as stated. See [NIST
FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) Table 3
for unchanged KEM sizes. No priority or production-security
claim.

Replay:
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
