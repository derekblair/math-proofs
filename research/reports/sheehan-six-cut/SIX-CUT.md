# Six-cut Hamilton-decomposition transfer and a four-bit parity space

Let a loopless quartic graph be cut along six named edge incidences, with
at least three vertices on each shore. On one shore define a 45-entry
integer spectrum S(P,q). Here P is a two-element subset of the six ports,
and q is one of three matchings of the four unused ports. Count spanning
paths joining the two incidence labels P such that their complementary
shore edges are two vertex-disjoint paths, covering every shore vertex,
with endpoint matching q. The two endpoint sets belong to separate
colors, so the spanning path and complementary cover can share vertices.
A component of a cover can be a single vertex where two incidences meet.

## Exact join

Each spanning cycle in a Hamilton decomposition crosses the cut a positive
even number of times, so the two cycles cross two and four times. Their
short-crossing cycle fixes the same P on both shores. The long-crossing
cycle is connected exactly when the two matchings on the other four
labels differ: equal matchings glue into two components, and distinct
ones into one alternating component covering all four ports. Thus
after using a common label order on both sides,

    D(G) = Σ_P Σ_{q≠r} S_left(P,q) S_right(P,r).

There is no extra factor of two: the short-crossing Hamilton cycle is
distinguished by its cut size, even when the decomposition is unordered.
This is a combinatorial cut identity. It differs from the
[four-cut transfer](../sheehan-sparse-decompositions/CUT-PRODUCT.md),
which pairs rather than avoids equal port matchings.

## Effective mod-two spectrum has four coordinates

Let M be a perfect matching of all six ports. Add three labeled closure
edges according to M, forming a quartic multigraph. If all closure edges
are loopless, [Thomason's pairwise parity theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf)
applies. Partition its Hamilton decompositions into the class where
all three closures lie in one cycle and the three classes each having
one specified outlying closure in the other cycle. Let f(M) be the
parity of the first class. The theorem applied to each of the three
pairs of closures shows that all three outlying classes have parity f(M).

For P in M, the corresponding outlier count is precisely

    Σ_{q≠M−{P}} S(P,q),

since the other two closures must connect the two-path cover into one
cycle. This remains true modulo two if there is a loop among the
closures and f(M) is set to zero. If the loop is P the spanning path
has impossible equal endpoints. If it is one of the other closures,
the two coincident incidences must be paired in any feasible cover,
forcing the excluded matching M−{P}.

On the other hand, deleting all three closures from the same cycle
leaves a spanning cover by three disjoint paths with endpoint matching
N, and the complement within the shore is a Hamilton cycle. Let a(N)
count such covers. The two perfect matchings M and N form one six-cycle
precisely when they have no common pair. Therefore, over F₂,

    f = H_6 a,

where H_6 is the matching connectivity matrix. This also holds in
the loop case because any N in a valid cover pairs any coincident
incidences, including the closure loop pair. The matrix H_6 has rank
four, the six-label case of the [Cygan–Kratsch–Nederlof rank theorem](https://arxiv.org/abs/1211.1506).
[Lean](SixPortParity.lean) checks the explicit basis and the relevant
parity arithmetic without using that general theorem as a black box.

For each P the three values f(P∪q) are the pairwise sums of the
three entries S(P,q) modulo two. Thus the spectrum modulo adding
a constant to all three coordinates per P is determined by four
bits, not the generic 30 quotient coordinates. This does **not**
determine the integer spectrum or its full raw parity vector.
Four independent actual shores already realize the full span on six
vertices. If one label pair is coincident, the matching N must contain
it, and the eligible columns of H_6 span dimension two; two disjoint
coincidences leave only one column. If a vertex has at least three
port incidences, a three-path cover is impossible and the effective
parity is zero. When it has exactly three, a feasible short path
uses one port there, and of the three complementary matchings only
one can use the forced remaining pair; hence every raw S(P,q) is even
as well.

## Exact finite replay

The C++ generator fixes the natural short spanning path and enumerates
every disjoint two-path cover reconstructible by a permuted list and
a split index. A reversed component or interchange of the two components
changes only its named ports. The join restores all relative labelings
preserving the original short pair and connecting the original long
cycle: two short-label permutations and 16 long-label permutations.
Coincident pairs are tracked explicitly; gluing creates parallel cut
edges exactly if the same pair of labels is coincident on both shores.

| Shore order | Blue path presentations | Distinct spectra with incidence aliases |
|---:|---:|---:|
| 6 | 116 | 88 |
| 7 | 897 | 499 |
| 8 | 7,828 | 3,712 |
| 9 | 76,315 | 32,022 |

All labelings of all retained spectra were tested for size combinations
(6,9), (7,8), (7,9), (8,8), and (8,9). Across these combinations,
4,741,523,740 of 4,905,401,920 profile/label comparisons produced
simple hosts. The minimum number of unordered decompositions was
16 in each of the five combinations. These are exact normalized
profile counts, not counts of distinct graphs. They do not cover other
shore orders or graphs without such a cut. In particular they do not
resolve the general Skupień lower-bound question; [his constructions](https://doi.org/10.1016/j.disc.2008.11.003)
already give the upper value 16 at arbitrarily large orders.

The Python script independently recomputes 144 literal local spectra
and counts all full decompositions of the five minimizing witnesses.
It also checks a distinct-port order-17 graph with 194 decompositions:
unlike real four-edge cuts, six-edge cuts do not force divisibility by
four. The parity replay checks the four actual basis fixtures, transport
compatibility and collision ranks among all 36,321 spectra.
Run `bash verify-six.sh <new-output-directory>` (C++20 and Python 3).
The graph bijections and large search are not formalized end to end.
No priority claim is made.
