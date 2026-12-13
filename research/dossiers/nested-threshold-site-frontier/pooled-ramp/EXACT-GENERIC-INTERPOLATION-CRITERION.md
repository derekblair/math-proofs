# Exact, enumeration-free interpolation criterion for the two-evaluation code

Use the [two-evaluation coupled-polynomial code](TWO-EVALUATION-COUPLED-FRONTIER.md) on four domains, with threshold h (polynomial degree <h and perfect whole-domain-plus-(h−1)-site privacy). In an all-online survivor pattern, let d be the number of surviving multislot sites, s_i the number of surviving singleton sites of domain i, and s their sum. A multislot site may hold any two or more distinct domains. Assume at least h total sites survive; with fewer than h, any P whose roots are all survivor labels makes the secret ambiguous. Put L=max(0,h−d).

**Theorem.** At generic distinct nonzero evaluation labels, this survivor pattern recovers the secret if and only if
```
2s ≥ 3L,        s−max_i s_i ≥ L.
```
In the positive case it reconstructs the complete three-polynomial tuple. In the negative case P(0) is generically ambiguous, not merely an auxiliary mask. This replaces the earlier 1,895,147-profile arithmetic replay with two exact inequalities, and applies to arbitrary four-domain topologies and privacy thresholds, not just the balanced 130-site rows. It does not assert generic necessity for other protocols.

## Constructing the required clusters

The homogeneous solver from the [previous proof](COUPLED-POLYNOMIAL-RECOVERY.md) reduces to an L-degree-dimension vector polynomial in dimension three. A singleton of type i constrains its value to a line v_i; any three distinct lines have independent generators. For generic interpolation it suffices to take t disjoint triples of different types and y=L−2t disjoint pairs of different types. The pair clusters force one zero value; confluent triple clusters force one zero value and derivative. Each cluster earns one unit of multiplicity per pair or two per triple.

Sort the sizes as s_1≥s_2≥s_3≥s_4. A placement into t triple clusters and y pair clusters exists precisely when the capacities of the four types can meet demands 3 or 2 and each cluster uses a type at most once. The elementary max-flow cut test is: for every k from 0 to the number of clusters u=L−t, the k largest block demands sum to at most Σ_i min(s_i,k). Indeed, the k selected blocks can get at most min(s_i,k) contributions from type i, and these are exactly the cut capacities after minimizing over which type vertices are placed with those blocks. The demand side is 3k for k≤t and 2k+t for k≥t. The right side is concave in k, so checking k=t and k=u suffices.

For each k the sum is the minimum of five expressions: choose j types of smallest size, use their sum, and add (4−j)k. This follows by choosing between s_i and k separately and then minimizing for fixed j. At k=t and k=u, the resulting inequalities reduce to
```
s−s_1 ≥ L,
max(0,2L−s) ≤ t ≤ min(floor(L/2), s_3+s_4, floor((s−s_1)/2), floor(s/3)).
```
Under the two claimed conditions this interval always contains an integer. The comparisons with the floor bounds follow from 2s≥3L and s−s_1≥L. For the remaining comparison,
```
2L ≤ 2(s_2+s_3+s_4) ≤ s_1+s_2+2(s_3+s_4),
```
so 2L−s≤s_3+s_4. This proves the cluster construction and hence sufficiency by the prior Hermite determinant proof.

## Why neither inequality can be relaxed generically

Factor out the distinct multislot roots if d<h; when d≥h all difference polynomials already vanish. For a fixed h-site-or-larger survivor pattern, if 2s<3L the two equations per singleton cannot force the reduced vector polynomial to zero. No nonzero homogeneous solution has P identically zero: the first coordinate of each v_i is one, so P identically zero would force the vector to vanish at every surviving singleton and multislot site. The generic translation argument from the [two-evaluation proof](TWO-EVALUATION-COUPLED-FRONTIER.md#sharp-generic-ceiling) then gives a homogeneous solution with P(0)≠0 over the rational field in the labels. If instead s−s_i<L for some i, take the reduced vector equal to v_i times the product of the other singleton labels' root factors. Its degree is <L, it obeys every constraint, and its first coordinate at zero is nonzero for **every** distinct nonzero choice of labels, including after the multislot factors are restored. This directly gives secret ambiguity.

## Worst-case budget for an arbitrary fixed topology

Let N be the total physical sites, D the number of multislot sites, and B the largest of the four **initial** singleton counts. The generic code tolerates all g-site all-online losses exactly when
```
g ≤ N−h−B,
2(N−g)+max(0,D−g) ≥ 3h.
```
A negative upper bound means no such nonnegative outage budget for the stipulated privacy model. The first inequality implies N−g≥h and is the physical triple-coverage test. In the valid range, g erasures can preserve all singletons of a largest type because g≤N−B. If g>N−B, removing every other site (within budget) also makes recovery impossible under the given privacy. For the second condition, choose g losses from multislot sites first to minimize d, so d_min=max(0,D−g). For d<h the rank condition 2s≥3L becomes 2(N−g)+d≥3h; for d≥h that inequality is automatic. Thus minimizing d and separately maximizing a surviving singleton count is sharp, although the two worst masks need not coincide.

For N=130,h=64 this gives
```
g_max = min(66−B, max(34, floor((68+D)/3))).
```
On the minimum-slot layouts at f≥2, D=3f−3 and B=65−floor((127+3f)/4); the displayed rule yields max(34,f+21). The f=0,1 layouts yield 33. Therefore all of the previous finite results follow without enumerating outage profiles. As a separate check, all 64,260 sorted integer count/L profiles with each s_i≤13 and L≤26 agree with the prior interval-packing replay. This remains a written proof; the algebraic generic setup, Lean verification, independent review and active security are separate.
