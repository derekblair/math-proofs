# Sharp Hall-clause setup frontier and a scoped share-rate obstruction

## Models

A fresh attempt has q×q physical trustees, with qualified grants every
g-rook matching (g cells with distinct rows and columns). An honest
erasure ACK is issued only after local scope-bound erasure and a
durable old-attempt tombstone. Already recoverable shares are never
recalled. The collector may be adversarial, issuing replayed and
reordered classical requests. For this setup optimum use one faulty
or exposed row/column, no extra early-exposure full line, and up to
one early honest spill cell (b=1,t=0,s=1). The earlier safe rook
cut has k=g−3 un-ACKed cover lines. We compare two actual promises:

- Parallel: the un-ACKed graph is covered by k parallel full lines
  of either orientation.
- One-minority: the un-ACKed graph can be covered by k full lines
  with at most one of the minority orientation, again allowing
  either orientation. Smaller covers may be padded.

A stale view is any subset of the un-ACKed lines plus the faulty
line and spill. With one silent row or one silent column, both
policies still have k parallel un-ACKed lines containing the
silence, so they retain the previous optimum q(q−k) ACK count.
The broader policy permits more actual ACK shapes and exposure
patterns, not more than the stated fault and speculation budget.
No share in a perfectly private view should leak any gate-mask
information, even after the collector sees its device capsule.

**Pure independent Hall-clause architecture.** Choose any family
of one-side deletion tests: for a set D of d columns require
at least g−d distinct active rows outside D, or use the transpose
for row deletions. Accept iff all selected tests pass. Each active
clause has one full field-word mask component, with independent
threshold-polynomial randomness and independently chosen mask
components conditioned on their XOR being the target. The
component is shared across distinct rows (or columns), replicated
to every eligible cell outside D. Its storage cost is q(q−d)
field-word records. Distinct trustee positions count once, and
packing labels or vendor keys is not counted as reduction of records.
For each fixed D, g−d is the largest threshold that admits all
g-rook matchings: a matching can use every deleted column
(d≤g) and q≥g. Clauses with d≥g are vacuous. Lowering a threshold
while leaving storage unchanged cannot improve its coverage.
No claim is made for sparsified support, coupled masks, different
span programs, different authorized sets, or compression with
external computational preprocessing.

## Exact optimality theorem

For b=1,t=0,s=1, the unique minimum-total-record families in the
architecture, without imposing a common deletion size beforehand, are:

| Stale family | Range | Chosen sizes in both orientations | Total / per trustee |
|---|---|---|---|
| Parallel | 6≤g≤q−1 | 1 | 2q²(q−1) / 2(q−1) |
| One-minority | 7≤g≤q−1 | 0,2 | 2q²(1+C(q−1,2)) / 2(1+C(q−1,2)) |

Within each indicated size every set D is required. The attained
costs are uniform over trustees, hence also minimize the largest
per-trustee record count within the architecture. Consequently
expanding the protected family cannot reduce the optimal parallel
setup cost in this architecture; permitting one minority line
forces the second, strictly larger cost. At q=8,g=7 the exact
frontier is 14 versus 44 field words per trustee (896 and 2,816
total). Both are far smaller than 3,003 per trustee for the prior
explicit replicated-XOR CNF that protects *all* nonmatching views,
which is a different promise, not a global setup optimum.

### Upper bounds: delete the obstruction or its spill column

Every g-rook grant passes all tests (at most |D| matching cells
are removed by D). For privacy choose the more favorable
orientation of the un-ACKed cover. After appending one fault line,
there are at most g−2 full lines and a single cell, with at most
B=1 (parallel) or B=2 (one-minority) columns in the selected
orientation. If c of these lines are columns, delete them. There
remain at most g−c−1 distinct rows, a failing size-c test.
One can instead delete the spill column in addition (if needed,
pad with any other column), so at most g−c−2 rows remain and the
size-(c+1) test fails too whenever c+1≤B. Thus testing sizes {1}
or {0,2}, respectively, finds a failing clause in all cases
including missing spill or nonmaximal cover. The figures count
setup words and do not predict measured latency or grant bytes.

### Exact hard witnesses and their rejecting clauses

Write an oriented witness as a full line union of a rows and i
columns, a+i=g−2, plus one spill outside both collections, and
also allow its transpose. Use i=1 for the parallel proof; use
i=0,1,2 for the broader proof. All are actual allowed hazards:
if i=0 the un-ACKed cover is a set of k rows and the fault is
one more row. If i≥1 use a rows and i−1 columns as un-ACKed
and the final column as the fault; then a+i−1=k. The number
of indexed witnesses of class i in either orientation is
Ni=C(q,a)C(q,i)(q−a)(q−i)>0.

Consider any column-deletion test of nonzero threshold. Unless
D contains all i full columns, some whole surviving column makes
all q rows active. Otherwise g−d>0 implies d<q; all a full rows
remain active, together with the spill row iff its column was
not deleted. Comparing a+1 or a against g−d shows the only
failing column tests are D exactly the i full columns, and D
those columns plus the spill column. The same logic gives the
only failing row tests at the a deleted full rows, or those
rows plus the spill row. Thus for a given size d each witness
is ruled out by exactly one clause for every appearance of d
in the list (i,i+1,g−2−i,g−1−i), with orientation tracked.
This also handles a duplicate list size: each appearance
comes from a separately oriented clause.

### A symmetric nonnegative dual proves the lower bounds

Give the witnesses of class i in *each* orientation total dual
weight q²·wi, uniformly within that class. For any fixed clause
of side and size d, symmetry under row/column permutations
means its weighted coverage across both orientations is

    q² × sum_i mi(d) wi / C(q,d),

where mi(d) is multiplicity in the four-size list above. This
calculation uses a multiset of indexed oriented witnesses, so
no uniqueness of a parameterization of the exposed cell
set is required. The clause's cost q(q−d) bounds the displayed
mass precisely when

    sum_i mi(d) wi ≤ Kd = C(q−1,d).

Any clause family covering all witnesses pays at least the total
dual weight 2q²·sum_i wi, by charging each witness once. If a
clause has strict inequality, it cannot occur in an optimum
matching that dual.

For parallel take (w0,w1,w2)=(0,q−1,0). Size 1 is tight;
sizes 2,k,k+1 strictly exceed w1 in capacity when 3≤k≤q−4,
since all corresponding binomials are at least K2>q−1.
The remaining sizes have positive capacity and zero mass.
Every singleton clause is necessary when only size 1 is used
(fix its crossing fault line in a hard witness).

For one-minority take (w0,w1,w2)=(1,5,K2−5). Sizes 0 and 2
are tight, contributing 1 and K2. Size 1 sees only 6<q−1.
Size 3 receives w2, or 2w2 if g=7 collides with g−4.
For q=8 even 2w2=32<K3=35; for q≥9 one has
K3=(q−3)K2/3≥2K2>2w2. For the remaining high sizes
g−4≥4 (when not already counted), g−3, g−2, g−1, the
masses are respectively w2, K2, 6, 1. The first two bins
are in [3,q−4] so have capacity at least K3>K2; the last two
have capacity at least K2 and K1 respectively. All other
sizes are strict. When only sizes 0 and 2 are selected,
the i=0 classes force each size-zero orientation separately
and the i=2 classes force each size-two clause separately.
This proves uniqueness as well as the exact costs.

**Strictly broader actual hazards.** In the 8×8 worked case
take three un-ACKed rows and one un-ACKed column, a distinct
faulty column, and one spill outside all those lines. Every
single deletion leaves a full line of the same orientation:
all fourteen-record layout's tests pass. Its two full columns
deleted is a failing size-two test of the new layout. This
is an actual stale hazard under the one-minority rule, not
just an arbitrary nonmatching false positive. Outside that
rule the broader scheme still accepts some nonmatching sets:
e.g. three full rows plus three full columns have matching
number six, but deleting two lines in either direction still
leaves a full line, so all size-zero and size-two tests pass.

## Information-rate lower bound for the scoped promise, not just exact matching

The following bound applies even to *arbitrary perfect* sharing
(not only independent Hall clauses), whenever the scheme admits
all g-rook grants and protects the actual parallel cut hazards
with k+b+t+s=g−1 and b+t≥1, 2≤g≤q−1. Here b lines may
be faulty, t additional lines may contain early emissions,
and s individual spill cells are allowed. The statement is
about those cuts being valid for privacy; if solo availability
is additionally required, use the previous feasible range.
Line faults and early emissions have the same lifetime scope.

Take the four residual cells in path order a,b',c,d as
(0,0),(1,1),(0,2),(1,0). Their disjoint-row-and-column graph
is exactly P4. Fix a (g−2)-rook context F in rows outside
the two residual rows and columns outside the three residual
columns, possible since q≥g+1. Then F plus any edge of P4
contains a g-rook grant. All independent residual sets (sizes
zero, one, two) yield real stale views after adding F:

* For zero or one residual cell the total count is at most
  g−1; use at most k parallel un-ACKed rows and b+t lines,
  then at most s spill cells.
* A nonedge residual pair shares a row or a column. Reserve
  one of the b+t lines for it, use k parallel un-ACKed rows
  on context cells and b+t−1 other lines on more context
  cells; the remaining s context cells are the spill.
  The equality g−2=k+(b+t−1)+s is the exact budget.
  The contextual cells avoid that residual line, so an early
  selection does not rely on fault/early overlap.

By privacy of F and all its unqualified extensions, conditioning
on the already-known shares of F gives an exact perfect P4
sharing, with the same secret entropy L. Strong submodularity
gives I(a:c|b')≥L and I(b':d|ac)≥L; H(b'c|ad)≥L by private
ad versus qualified ab'cd. Expanding yields
I(a:c|b')+I(b':d|ac)+H(b'c|ad)
=H(c|b')+H(b'|a)−H(c|a)+H(c|ad)≤H(b'c).
Hence H(b')+H(c)≥3L on average given F, and unconditionally
as well. Every disjoint pair on the full grid can be the middle
pair by coordinate permutations. Sum over the regular
disjointness graph, of degree (q−1)², to obtain

    sum of all q² share entropies ≥ (3/2) q² L.

This does not impose requirements on any other nonmatching
coalitions. The graph entropy ingredient is classical;
embedding the whole privacy minor inside the *actual*
stale-family promise is the added step. For a scalar linear
scheme over a field, every cell requires at least one row:
it belongs to a g-rook grant, and any g−1 cells of that
grant are themselves protected by the same line/spill budget.
Two disjoint cells cannot both have one row by the entropy
inequality. Thus all one-row holders share a single row
or a single column (at most q), and any scalar MSP requires
at least 2q²−q rows. For 8×8 this is 120 rows. These lower
bounds leave a gap to the pure Hall family optima and do not
show impossibility of a smaller different architecture.

## Prior and security boundary

The row-count optimization is an exact covering dual for
independent threshold clauses, not a monotone circuit
lower bound. [Babai, Gál and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/GAL/SPAN/COMBINATORICA/final.pdf)
show polynomial **non-monotone** span programs for matching.
The exponential lower bound in [Monotone Circuit Complexity
of Matching](https://arxiv.org/abs/2507.16105) addresses
**Boolean monotone circuits**, not span programs; generic
secret-sharing synthesis and the [worst-case linear sharing
bound](https://eccc.weizmann.ac.il/report/2026/146/) do not
resolve exact rook MSP complexity. The P4 obstruction is
classical graph-secret-sharing entropy (e.g.
[Csirmaz and Tardos, arXiv:1302.4609](https://arxiv.org/abs/1302.4609));
the conditional context selected above must be private in the
specified promise, rather than merely unqualified for matching.
No general span-program resolution or publication priority claim.

The constructive side is exact statistical independence (zero
information; no probability of layout failure) under trusted
dealer/preprocessing, type-scoped private provisioning,
authentic monotone ACK state, and independent fresh sharing per
attempt. A QPT observer with classical requests/exposures
and a permitted lifetime view learns no gate-mask information;
the downward-closed private exposures support adaptive classical
index choice. Payload encryption/privacy using assumed
suitable authenticated [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final)
and [AEAD](https://www.rfc-editor.org/rfc/rfc5116.html) composition
is outside these setup/entropy proofs. No coherent oracle,
deployment, measured latency, primitive dominance, post-release
recall, or permission to reuse exposed material is claimed.

Frontier.lean kernel-checks the exact dual capacities and
tight bins for q=8,g=7, the worked counts, and scalar context
budget arithmetic. The parametric binomial comparisons, weighted
cover argument and entropy reasoning above are written proofs.
verify.py enumerates literal 8×8 hard witnesses with independent
bitset tests, extends dual checks over a range, checks a strict
broader hazard, and verifies actual P4 minor membership. No
keys, credential state, policy asset, or external service is used.
