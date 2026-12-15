# Sharp stale-private release distance on rook grids

## Setting

A trusted dealer gives private states to the cells of an 8×8 grid.
The trusted policy chooses an authentic, fixed public release cohort
A of n distinct physical trustees, and a private honest collector
gets one tagged local message per member with no other secret-dependent
helper, verifier information, or transcript. Context selection and
metadata do not themselves leak the key. An observer's protected
lifetime state F is contained in four unacknowledged parallel lines
(or, in the broader promise, at most one of the four perpendicular
to the others), one faulty whole line of either orientation, and one
other spill cell. Budgets may be underused. Either promise allows any
five parallel lines and a cell. The residual view is perfectly
private even when taken jointly across setup components. The
collector's private responses are not automatically part of F; any
response for an additional trustee acquired by the observer must be
counted in its view and can invalidate scope. The active correctness
test allows up to e arbitrary response substitutions and r known
erasures, for every supported honest input and positions; active
fault and passive state are separate budgeting assumptions. Fresh
attempts use independent sharing. This is a classical statistical
and zero-error model, not a deployed protocol, cryptographic
authentication claim, or arbitrary adaptive-rushing privacy result.

## 1. Exact distance frontier

Let n=8a+j, 0≤j<8. For either of the two promised stale families the
best possible Hamming distance between honest release vectors for
different keys, optimized over the layout and private sharing, is

    d(n) = max(0, 3a + max(0,j−5) − 1).

Distance zero means even honest exact key reconstruction is impossible
from such a cohort, not that zero is a useful decoding distance.
At fixed n choose the private scheme without imposing that all
cohorts of size n use the same fixed share budget. Both parts extend
to a q×q grid with a maximum of h whole lines in a stale cover,
arbitrary h parallel lines allowed, and ≤s spill cells (arbitrary
spill within the budget), assuming 0≤h<q. The corresponding formula is

    max(0, (q−h) floor(n/q) + max(0,(n mod q)−h) − s).

**Converse, arbitrary nonlinear local replies.** Sort the row loads
r_i of A in descending order. The first h contain at least
ha+min(h,j); if the h-th row has more than a cells they contain at least
h(a+1), and otherwise the remaining rows have ≤(q−h)a cells, leaving
≥ha+j for the first h. The h=0 case is trivial. Take these entire rows
and up to s other cohort cells as a permitted lifetime view. Its
intersection with A has size ≥min(n,ha+min(h,j)+s). Exact privacy
makes F's local honest messages independent of the key, so for any two
possible keys there are supported honest response vectors agreeing on
those positions. This bounds their distance by the displayed formula.
Pre-sampled independent local response coins can be included in the
corresponding states; adding secret-dependent verification material at
the collector changes the model. No exchange of the adversary's
runtime information with the caller is required for this zero-error
converse: correctness must hold on every supported realization and
allowed corruption at once.

**Geometric achievability.** Index the rows and columns modulo q. Take
a disjoint translated perfect matchings c=r+i, i=0,…,a−1, and j
edges of the next translated matching (omit that partial layer if j=0).
Each line hits at most one edge in each matching. Therefore any h lines
meet at most ha+min(h,j) cohort cells, including mixed orientations,
and s spills add at most s. The converse attains that capacity, capped
at n, even for the parallel promise. This is why both promises have
identical optimum cohort sizes for the correction problem, although
their protective sets and Hall setup storage differ.

**Statistical coding achievability.** Let t=n−d(n). When d(n)>0, use
distinct locators and polynomial responses. Using t independent
uniform low coefficients and m≥1 high coefficients for the key,
a degree-at-most t+m−1 polynomial gives distance at least
n−t−m+1=d(n)−m+1. Every at most t evaluations are independent of the
key given the public context: for k such points the first k
coefficients fill the observations bijectively by Vandermonde, even
conditioned on all other coefficients. A polynomial difference of
full degree t+m−1 with that many prescribed roots shows equality of
cross-key distance in this scheme. In particular m=1 reaches d(n).
More generally m=d(n)−2e−r>0 gives unique exact recovery from e
unknown errors and r known erasures and raw download nL/m for a key
block of entropy L (block divisibility understood). The usual distance
proof is direct: puncture r erasures, then two distinct admissible
codewords cannot both be at distance ≤e from the received vector.
Conversely two honest response vectors for distinct keys at distance
≤2e+r give an ambiguity by erasing up to r differing positions and
splitting the remaining at most 2e differences into two groups of
at most e. This is an exact layout/distance frontier, not a claim of
global optimal download at every nonregular cohort size.

| Required guarantee | Minimum cohort n |
| --- | ---: |
| Genuine replies only | 7 |
| Flag one changed reply, or recover one known erasure | 8 |
| Correct one arbitrary wrong reply | 14 |
| Correct one wrong reply plus one erasure | 15 |
| Correct two wrong replies | 16 |
| Correct two wrong replies plus one erasure | 22 |

Flagging a changed reply requires rejecting every one-coordinate
nontrivial change to an honest vector while accepting honest ones,
not quietly returning an incorrect key. Minimum cross-key distance
≥2 is necessary; the optional [8,7,2] polynomial code also has
full code distance 2, so truly flags one change. An 8-rook grant
retains flag/erasure but cannot correct even one unknown wrong reply.
No ninth trustee or any cohort of at most thirteen trustees repairs
that impossibility in this setting. For explicit minimal n=14 take
the union of two cyclic matchings over a 7×7 subgrid, which contains
a legal seven-rook grant. All minimum-size correction cohorts are
characterized by maximum line occupancy ≤2. Sufficiency follows
since five such lines and a spill meet ≤11 cells. Necessity: if a
row or column has load ≥3 but its five heaviest lines have sum ≤10,
the other three lines contain ≥4, so the sixth load is ≥2 and the
first five actually contain ≥3+4·2=11. Thus a permitted stale view
can cover at least 12, leaving distance ≤2. At n=14 the simple
[14,12,3] polynomial has one secret coefficient and eleven masks.

The optimum raw payload is exactly 8L for eight-rook detection or
single known erasure, and 14L for minimum-size one-error correction.
For eight rooks and each i choose six other cells as a private view
and puncture the one other response; the remaining seven determine
the key, hence i's local reply must carry at least L by conditional
entropy. Detection for arbitrary nonlinear schemes implies every
puncture of one response determines the key (else cross-key
distance ≤1). For fourteen, degree≤2 and 14 cells across eight rows
give at least six degree-two rows. For each i choose five double rows
avoiding i and another cell for spill, giving eleven known private
responses. Puncture the two unexposed replies other than i; the
distance requirement means key is uniquely determined. Hence each
reply requires ≥L, attained by the polynomial scheme. Both are
capacity lower bounds in bits, not just bounds on an equal-width
linear implementation. The optional eight-rook [8,7,2] layer
requires one new key-length share per trustee per perfect matching
to which it is provisioned (5,040 slots each if provisioning all
40,320 grants separately). A single fixed provisioned 14-cohort
adds only one field word per member; it does not promise fault
correction on arbitrary chosen cohorts or availability if a whole
line withholds enough responses. Integrity and stale privacy do
not substitute for consent, erasure, or availability.

## 2. Eight-rook detection without extra setup

One can get exact detection or recover a known erasure on every named
eight-rook grant, keeping the old 14/44 field words per trustee
unchanged. Total raw reply is 16 words instead of the setup-free
56-word route of reconstructing each seven-subgrant independently.

For each Hall clause with threshold k=7−|D|, the eight-rook cohort
survives D at exactly k+1 distinct locators. Its stored polynomial
P has degree ≤k−1. Let λ_i denote zero-evaluation Lagrange weights
over all k+1 survivors. They give both identities

    sum_i λ_i P(x_i) = P(0),     sum_i x_i λ_i P(x_i) = 0,

because xP has degree ≤k and value zero at zero. Each trustee sends
two local sums: U_i over row-oriented clauses and V_i over
column-oriented clauses, each weighted by λ_i at that trustee,
with absent slots zero. The collector's key is sum_i(U_i+V_i).
Crucially locators x_i (row) and y_i (column) are constant across
the respective clauses for a given trustee; both are nonzero.
Therefore the collector also checks

    sum_i x_i U_i = 0,          sum_i y_i V_i = 0.

A change of one trustee's two-vector with any nonzero component
breaks at least one parity. A single known erasure is solved by
the two equations. No claim to correct one error or tolerate one
erasure and one error together. Projection preserves all full-state
private coalitions and cannot cure the existing off-promise
nonmatching false positives (e.g. three full rows and three full
columns qualify under either Hall family, though may not be a
permitted named grant). An optional independent ramp with the same
key preserves joint stale privacy: conditioned on the key, its
randomness is independent of the old layer, and each protected
layer marginal is itself constant as a function of the key.

## 3. Rigidity of a one-word Hall-only linear reply

For fixed nonzero row and column locators and unchanged independent
polynomials, exactly one scalar linear local response from each of
the eight trustees can detect one replacement on a named eight-rook
grant **if and only if** the reciprocal column locators 1/y_i are
a nonconstant affine function of the reciprocal row locators 1/x_i
on that roster. Use |Ffield|>8. This is not a converse for mixed
word lengths or all nonlinear responses.

Write C for the linear image of all honest underlying polynomial
tuples in the vector of eight replies. This is a full linear image
because the uniform gate key is the sum of independently uniform
clause constants, so every polynomial tuple is supported. Exact
single-error flagging forbids any coordinate unit vector in C.
Therefore for each coordinate some dual parity of C is nonzero
there. Each dual restriction of a coordinate to zero is then a
proper hyperplane; at most eight hyperplanes cannot cover C^perp
over a field with >8 elements. Choose h in the dual with all
coordinates nonzero. A correct decoder, even if nonlinear, implies
the linear key functional factors through C as a linear functional,
so pick a decoder row d by extending to the whole field space.

For any clause with eligible set I and |I|=k+1, let w_i be its local
linear gains on its stored evaluations; x_i below denotes its own
orientation locators. Independence of polynomials implies
(h_i w_i) on I annihilates all degree ≤k−1 vectors.
Its one-dimensional annihilator is generated by
v_i=1/prod_{l∈I,l≠i}(x_i−x_l), from Lagrange's top-coefficient identity.
The scalar multiple is nonzero, else nonzero h_i forces all gains
zero and this clause constant cannot affect the key. Similarly,
(d_i w_i) is the zero-evaluation functional on this code, so it is
its Lagrange interpolation row plus a multiple of v. The zero-
evaluation row has entries v_i prod_{l≠i}(-x_l), whose ratio to v_i
is C_I/x_i with nonzero common C_I. Therefore

    d_i/h_i = A_I/x_i + B_I, with A_I nonzero, on I.

Within one orientation all eligibility sets overlap on at least
two distinct locators (sets have size at least six among eight)
and cover all eight. Their affine pairs must agree. Comparing the
two orientations yields the necessary reciprocal-affine relation.
For sufficiency let z_i be a common vector with representations
z_i=A_I/x_i+B_I in both orientations, A_I nonzero. Set h=(1,...,1).
For each clause use local gains w_i=(C_I/A_I) v_i. Their sum on any
valid polynomial is zero, and the z-weighted sum is P(0) by the
identity above. Summing gains across all clauses gives one word per
trustee, all-ones parity, and decoder z. It detects every nonzero
single-position change. For fixed label sets, at most 8·7=56 affine
maps are possible, since the images of two distinct given row
reciprocals determine the map. Thus at most 56 of 40,320 named
eight-rook grants admit this exact 8-word linear Hall-only method.
For the toy labels 1,…,8 over F_257, finite tests find exactly one.

## 4. Verification and prior

The polynomial privacy masks and distance are classical Shamir /
[Reed–Solomon](https://doi.org/10.1137/0108018); prior robust and
communication-efficient threshold-sharing comparisons include
[Huang–Langberg–Kliewer–Bruck](https://arxiv.org/abs/1505.07515)
and [Bitar–Jaggi](https://arxiv.org/abs/2002.03374), whose limited-
knowledge hashing model is distinct from zero-error correction over all
supported input pairs. The contribution
here is the exact geometric occupancy for this non-cardinality stale
family, orientation-split parity with unchanged Hall states, and the
fixed-label Hall-only rigidity, not new RS/ramp theory or priority.

Distance.lean kernel-checks the top-five sorted-occupancy inequality,
the balanced gap formula, and fixture endpoints. The coding,
entropy, and rigidity arguments are written proofs, not mechanized.
check.py audits all 65 roster sizes, every occupancy histogram and
all five-line unions for the cyclic construction; it checks exact
single-symbol changes on toy codes, the 14-cohort pivotal property,
Hall parity erasure recovery, and the toy-label affine permutation
count. No real target, secret, credential, attack, network, deployment,
post-release recall, or claim about a new encryption algorithm.
