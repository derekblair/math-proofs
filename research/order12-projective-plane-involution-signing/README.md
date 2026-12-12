# A rooted 30-variable signing reduction for the involutory order-12 lane

This does not settle existence of a projective plane of order 12.
It applies only to the possible class admitting a collineation of
order two. In particular nothing here excludes trivial-group planes
or planes with collineation group of order three.

## Predecessors and what is additional

By the standard classification of involutions of a finite projective
plane, an order-12 involution, if it exists, must be an elation: the
homology case needs odd order and the Baer case requires square order.
See the involution result in [Moorhouse's Incidence Geometry notes](https://ericmoorhouse.org/handouts/Incidence_Geometry.pdf).
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf)
gives the unsigned elation quotient, identifies lifts with square-odd
binary signs, describes the gauge equivalence, and proves that
admissible gauge classes are empty or an affine space over H¹.
Those equivalences are not new here. The [Akiyama–Suetake–Tanaka
paper](https://onlinelibrary.wiley.com/doi/abs/10.1002/jcd.21869)
proves that any collineation group of an order-12 plane has order
1, 2 or 3. The new calculation here is an explicit rooted row
elimination of the lift equations, with at most 30 remaining
binary unknowns for any fixed unsigned order-12 quotient, and a
quotient-automorphism screening consequence. We did not search
the space of all such unsigned quotients or establish priority
over all literature for these refinements.

## Elation semibiplane preliminaries

Use n=2g for the general model. There are ng moving point pairs
and ng moving line pairs. Rows and columns are partitioned into
n classes of g each: a moving line intersects the fixed axis at
one of its n noncenter points, and a moving point lies on one of
the n nonaxis fixed rays through the center. In either direction
every class pair contains one permutation matrix. Two rows in
the same class are disjoint, and two rows in different classes
intersect in exactly two columns. The column rule is the dual
one. This is the elation semibiplane of Moorhouse.

For each incidence between row and column pairs, a bit chooses
the parallel or crossed lift matching on the two pairs. Any
unsigned square (a row pair's two common column pairs) has
odd sign sum exactly when both choices of sheets give exactly one
common point. Necessity follows by counting same/different sheet
matches. Conversely the new rows are the two sheets of every
moving row, one common fixed-axis point per row class, one fixed
ray per column class, and the entire fixed axis through the
center. Same-class moving rows meet only at the class's fixed
axis point; different-class moving rows meet in exactly one
moving point by the square sign; the other intersections follow
from the block permutation rule. All n²+n+1 rows have length
n+1. The total number of point pairs occurring on these rows
is exactly the total number of point pairs and no pair repeats,
so they form a projective plane. The deck swap is an elation.
Gauge flips of individual row/column sheets act by adding the
endpoint values to the edge sign. The signs modulo gauge are
therefore empty or an affine F2-space of size 2^d, where d is
the usual square complex H¹ dimension.

## 2-factor elimination at a root row

Fix one root row r, and write i=0..n−1 for its n adjacent
columns, one from each column class. The (n−1)g other-class
rows correspond bijectively to unordered pairs ij of those
column labels: each such row meets r at exactly two columns,
and every pair has exactly one other common row. Since
n=2g, there are exactly n(n−1)/2 such rows. Write s_ij for
them. Let the g−1 other rows in r's class be the anchors.

Every nonroot-neighbor column c in class j meets exactly one
anchor t (the block permutation to r's class), and its
remaining n−1 rows define the edges s_ik of a simple 2-factor
F_c on the n−1 vertices other than j. Indeed it is disjoint
from the root-neighbor column at j, and meets every other
root-neighbor column at exactly two edge rows. The g−1 such
factors in any column class j partition the edges of K_(n−1):
any s_ik with i,k distinct from j must belong to exactly one.
For n=12 these are five 2-factors per deleted K11.

Flip each root-neighbor column to set its root sign to zero.
Each row s_ij can then normalize its sign to zero at the lesser
endpoint and one at the greater endpoint, since the square
containing r prescribes their difference. Independently flip
each nonroot-neighbor column to make its incidence to its
anchor t zero. On a factor edge ik represented by s_ik, orient
it from i to k if its sign in column c agrees with its sign
at root-neighbor i, else orient it from k to i. At a vertex i
of F_c, its two incident edges are the two common rows of c
and root-neighbor i. That square has odd sum precisely when
one factor edge points toward i and the other away. Thus the
squares involving root-neighbor columns are solved exactly by
consistently directing every factor cycle, one bit per cycle.
For n=12 each F_c has at most three cycles, hence at most 180
bits over all 60 nonroot-neighbor columns.

Now fix anchor t. Its n columns are one per column class.
Any two have common rows exactly t and some s_ik. Conversely
every s_ik meets t in exactly two columns, so labels these
column pairs bijectively. Their square yields a two-variable
XOR equation pairing the cycle containing that edge of the
first column's factor with its counterpart in the second.
Define G_t by splitting each vertex of K_n (an anchored column)
into one vertex per cycle of its factor and attaching each
K_n edge to the two cycle vertices selected by its s_ik.
There are no loops or multiple edges, and the degree of a
cycle vertex is its factor cycle length: an edge in that
factor occurs exactly once in the anchor's K_n equations.
Thus the local equations either have an XOR contradiction
around a cycle of G_t or leave one flip per connected component.
Remaining squares are exactly those between nonroot-neighbor
columns of different anchors; substitute these flips into
their explicit affine equations. They have at most four terms.

After the preceding sign normalizations, flipping a fixed anchor
row and all its n columns simultaneously preserves the normal form
and flips all the anchor's components. These g−1 actions are
independent. In fact they give the entire residual gauge:
a flip at r forces its root-neighbor columns and all s_ij
rows to share that flip by the pinned prescriptions; every
other column flip is the same as its own anchor's flip.
Subtract the global trivial simultaneous flip, leaving precisely
the g−1 independent anchor flips. Fix one component per anchor
to zero to eliminate them. Thus the exact post-local variable count
is sum_t components(G_t)−(g−1), and d is this count minus
the rank of the surviving cross-anchor system if consistent.

## The order-12 bound of 30

For n=12 each G_t has at most 36 vertices and exactly 66 edges.
Its minimum degree is three. Every size-four component is K4.
Each original column has effective degree 11 across all its split
vertices. It must have some vertex in a non-K4 component, since
otherwise its degree would be a multiple of 3. Hence there are at
least 12 vertices in non-K4 components.

Suppose there are at least eight connected components. At most nine
are possible (every component has at least four vertices).
For eight or nine components the size sum ≤36, edge upper sum
Σ binom(size,2)≥66, and non-K4 vertex sum ≥12 leave only
(4,4,4,4,4,4,5,7) and (4,4,4,4,4,4,6,6), checked in ordinary
Lean and Python. In either case the 12 non-K4 vertices represent
all 12 columns exactly once. In the first case any size-five
component vertex has degree three or four, incompatible with
degree 11 modulo 3 when the others for its column are K4
vertices. In the second case the 66-edge total forces two K6s.
They partition the column labels into two six-sets. Each K4
would then repeat an edge within one of those K6s by the
pigeonhole principle, impossible in a splitting of K12. Thus
each G_t has at most seven components and the five anchors give
at most 5×7−5=30 residual variables. This is a universal upper
bound for fixed unsigned quotients, not a statement that every
quotient satisfies even the local equations. For example if all
G_t are connected for one root, at most one lift class exists.

## Quotient symmetry screening

Take only point/block-preserving automorphisms of the unsigned
quotient. Its row and column classes are intrinsic: different
vertices are in the same class precisely when their incidence
sets are disjoint. Thus automorphisms preserve the required
class structure, and act on admissible gauge classes. The
following assertion is about a fixed CLASS, not just an
exact signer representative. If a quotient automorphism φ fixes
the class of α, then
  α(φu,φv) = α(u,v) + f(u) + f(v)
for a suitable vertex function f. On moving point/line copies
map (u,b) to (φu,b+f(u)); extend to the fixed axis points, fixed
rays and center using the corresponding class permutations.
This is an explicit collineation of the same lifted plane,
commuting with the deck elation, even if φ does not fix α itself.
If φ is not identity on the quotient, the generated group is
larger than the deck group and contains an involution.
The Akiyama–Suetake–Tanaka restriction rules this out at order 12.

Therefore an order-12 quotient admitting a lift must have its
type-preserving automorphism group act FREELY on its 2^d lift
classes. Its order divides 2^d, hence it is a 2-group; if d=0
it is rigid. In particular no quotient with an odd-order
automorphism can lift. A concrete subclass ruled out is a
quotient whose blocks are all left translations in a common
regular group of order six: simultaneous right translations
on all classes commute with every block and include an
order-three automorphism. This consequence applies even if a
candidate's chosen signer appears to break the unsigned
symmetry. It does not apply to planes without an involution.

## Executable checks

Run `LEAN=/path/to/lean sh replay.sh`. The full-square GF(2)
solver and the independently arranged 2-factor/cycle solver
agree on generated quotients of PG(2,4), PG(2,8), and PG(2,16).
The second solver reconstructs a full lift and tests every
point pair and line pair. The explicit order-six shift
semibiplane is a negative control: the uncompressed solver
gives a 27-square odd dependency, and the compressed solver
already gives three inconsistent equations at one anchor
(root 0). This is not a negative example at order 12.
Input for arbitrary candidates is JSON `A[i][j][a]`, an
n×n table of permutations of range(n/2); use
`python3 verify.py candidate.json --all-roots`.
Lean checks the order-12 size-partition sieve and arithmetic.
The full plane equivalence and group-screening reasoning are the
written arguments above, not end-to-end Lean theorems.
