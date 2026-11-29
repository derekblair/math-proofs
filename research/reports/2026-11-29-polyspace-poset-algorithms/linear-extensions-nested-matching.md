# Nested matching improves exact polynomial-space linear-extension counting

**Result.** Deterministic O*(2.47144^n) bit time and polynomial space for
plain exact counting of linear extensions of an arbitrary explicit n-element
poset. Ranking, unranking and exact uniform sampling have the same bound
using a polynomial number of count calls. This improves the
[paired-residual bound](linear-extensions-paired-volume.md) within this
draft; it does not improve the jump histogram.

## Two levels of groups

Find a maximum comparability matching of M edges. Its matched pairs and
unmatched singleton labels are the original units. Put an auxiliary edge
between units with any cross comparability and choose a maximal matching.
Let x denote the number of edges joining two matched-pair units and y the
number joining a pair unit to a singleton. There is no singleton-singleton
edge, since the original matching is maximal. The chosen matched unit
pairs and every unmatched unit form first groups. Put an edge between
two first groups if they have a further cross comparability, and take
a maximal matching of s such edges.

## Branch U: directed free-subset midpoint potential

Use the earlier [order-volume expansion](linear-extensions-volume.md) for
all unmatched labels, so the core has 2M labels and there are at most
2^(n−2M) signed terms. In the core, each of the x selected double-edge
unit pairs gives a four-label block with three retained arcs: its two
original directed comparisons and one cross-comparison witness. Use the
remaining matched edges as two-label blocks. The retained arcs are
constraints, not their transitive closure; dropping extra comparabilities
only enlarges the allowed split choices.

For each free subset S of a block, define w(empty)=1. For nonempty S let
a(S) be the sum of w(I) over proper ideals I of the retained arcs restricted
to S, and b(S) the sum of w(S minus I) over nonempty ideals I. Set

    w(S) = max(a(S), b(S)) / (2^|S|−1).

The sums only call weights of smaller sets. Adding the omitted term w(S)
makes either full child sum at most 2^|S| w(S). In a recursion interval
the free labels are those in the right ideal and not the left one. The
restrictions of an actual midpoint ideal to its free blocks respect these
local arcs; left boundary labels elsewhere do not invalidate that fact.
Ignoring the required midpoint cardinality, independent local choices
give a bound 2^k times the product of the current block weights, for either
child-weight sum, where k is the number of free labels.

Multiply by 4^k for the potential of a k-label recursion interval. Since
a real midpoint splits k into floor/ceil halves, the sum of child
potentials is at most 2 times the parent for even k and 5/2 for odd k.
The recursion depth is logarithmic. Even scanning all 2^k candidate
subsets costs at most the potential up to polynomial work: the empty
term contributes 1 to either proper sum, so w(S)≥2^(−|S|). The denominator
and sign treatment of the earlier volume evaluator is unchanged.
Enumerating all eight directed witness positions gives the maximum
four-block w=124/315, versus (2/3)^2 for separate pairs. Consequently

    U = 2^n (8/3)^M (31/35)^x.

## Branches B and C: deleting units before paired integration

Apply the [six-term residual pair evaluator](linear-extensions-paired-volume.md)
to any core whose complement consists of independent pair/singleton units.
Starting from 2^n(3/2)^M, core deletion of one original pair unit multiplies
the upper bound by 2^2/(3/2)=8/3, and deletion of one original singleton
multiplies it by 2. In branch B delete all units incident with the first
matching. This eliminates all cross-unit edges and gives

    B = 2^n (3/2)^M (64/9)^x (16/3)^y.

In branch C delete all units of every group hit by the second matching,
and one unit from every surviving first matched pair. The surviving
first groups have no cross edge and each now has one unit. Unmatched
original units of the first auxiliary matching had no mutual edges, so
each second matched pair hits at least one paired first group. Relative
to the baseline x+y deletions, each second matched pair adds exactly
two unit deletions: four instead of two if both groups were pairs, or
three instead of one otherwise. Charge every deletion at most 8/3:

    C = 2^n (3/2)^M (8/3)^(x+y+2s).

## Branch A: stronger weighted antichain bound

Use the existing polynomial-space weighted-ideal algorithm, bounded by
2^n times the antichain polynomial at z=1/4. Retain one cross comparison
within each paired first group and ignore any extra internal relations.
The group graphs are an isolate, an edge, a path on three vertices
or a path on four vertices. Their independent-set polynomials at z=1/4
are 5/4, 3/2, 29/16 and 35/16, respectively. Relative to independent
vertices, first pairs already give factors (24/25)^M, (35/36)^x,
and (29/30)^y in the product.

For each second matched pair retain one witnessed cross edge. Subtract
from the product of the two group weights at least the product of
the weights of independent sets containing their respective endpoints.
Every endpoint has weight ≥1/4, and in a four-vertex path every endpoint
has at least one nonneighbor and hence weight ≥5/16. If neither group
has three vertices, the relative factor is at most 48/49; if either has
three, it is at most 825/841. These constants cover all group-size
pairs; they are attained as conservative losses for four-plus-four and
three-plus-three, respectively. At most y second pairs involve a
three-vertex group, so dropping every other constraint gives

    A = (5/2)^n (24/25)^M (35/36)^x
        [(29/30)(825/841)(49/48)]^y (48/49)^s.

## Uniform bound, implementation, and verification

Compare U,A,B,C exactly as rational numbers: all bases are fixed rationals
with exponents O(n), so this requires only polynomial time and space.
Choose the smallest whole evaluator. It is at most their weighted geometric
mean with weights [620,18970,211,199]/20000, respectively. Raising that mean
to power 20000, the factors associated with M, x, y and s are each less
than one; the remaining constant satisfies
2^1030(5/2)^18970 < (30893/12500)^20000. This proves the asserted bound
with the same polynomial-space streaming and bit sizes as the inherited
evaluators. No runtime sorting oracle, power of a machine floating point,
or assumption about empirical branch selection is used.

The JavaScript certificate verifies those five exact inequalities, the
eight local four-label orientations, 58 local second-group placements,
and 1,849 empirical profiles with exact checks of the grouping and
antichain inequalities. The Python reference reuses the actual midpoint
volume evaluator and tested all three volume constructions against a
separate subset-DP oracle on 1,251 instances, plus 222 rank round trips.
It exercised all four branch choices. Lean checks the local finite weight
recurrence and numerical group factors; the general algorithm and
runtime proof are written mathematics. No priority claim.

Primary comparisons: [Kozma and Tan, polynomial-space poset algorithms](https://arxiv.org/abs/2611.23653)
and [Oka, faster exact counting with exponential space](https://arxiv.org/abs/2608.19505).
