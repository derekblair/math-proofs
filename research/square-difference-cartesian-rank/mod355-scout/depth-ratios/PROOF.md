# A depth-ratio barrier and an arbitrary-width product barrier at (5,71)

Use k low 5-digits and e low 71-digits, k,e≥1, so F=5^k 71^e is the square root of the modulus in Naslund's low-code lift. This proof concerns the (5,71) replacement in the parent packet, nominal needed power f>.024 at alpha=0.7580758318008816. It applies to arbitrary selected low codes and widths in the stated ranges; no statement about arbitrary high-digit-dependent schedules, other component groupings, or the unrestricted exponent.

At 5, the uncolored square relation on distinct k-words is the lexicographic power of the cycle graph C5: first differing digits are adjacent if their difference is ±1. In particular it is symmetric. Its independence number is 2^k: occupied first digits of an independent set must be independent, with at most two choices, and induction applies independently to each suffix. The bound is attained by the same two nonadjacent digits at each position. At 71 the first-difference relation is a tournament, whose maximum transitive subset on e-words has size 9^e, by the same first-digit induction for transitive subsets and the exact single-digit chain census.

For any time t in the interior of the common interval, consider the code points whose interval interiors contain t. Their 5-words are all distinct: if two had the same 5-word, their 71-words must differ and one direction of their 71-comparison forces disjoint interval interiors. Their 5-words are independent, because adjacency in the symmetric 5-graph makes at least one combined direction compare, whatever the 71-words do (equality in 71 permits both). Hence there are at most 2^k simultaneously active points. Integrating over t gives total width ≤2^k. The same independence argument for all points with a fixed 71-word gives cardinality at most 2^k 71^e in the entire low code, without reference to widths.

A second cardinality bound uses cliques of the 5-word graph. Choose uniformly one adjacent pair of root digits, and recursively choose adjacent pairs in each child, independently at every level. Every resulting subset of 5-words is a clique of size 2^k, and each fixed 5-word belongs to it with probability (2/5)^k. Among low-code points with 5-words in one such clique, 71-words are all distinct (a repeat across different adjacent 5-words gives a directed two-cycle). Their 71-tournament must be transitive, so there are at most 9^e of them. Averaging over the random clique bounds m≤(5/2)^k 9^e. Thus
```
total width ≤ 2^k
m ≤ min((5/2)^k 9^e, 2^k 71^e).
```
By concavity, at f=.024 the full low moment is at most m^(1−f)(2^k)^f. Its ratios to the required threshold F^t, t=2alpha−1, are bounded by each of
```
A^k B^e,  A=((5/2)^(1−f)·2^f)/5^t, B=9^(1−f)/71^t;
C^k D^e,  C=2/5^t, D=71^(1−f−t).
```
The rational checker verifies B<1 and A²B³<1, and also C<1 and C^15 D<1. Therefore the proposed replacement is impossible for every e≥3k/2 or k≥15e. Monotonicity of powers on widths ≤1 extends the rejection from .024 to larger f.

There is a second independent consequence for balanced Cartesian codes: take an uncoupled digitwise product of k one-depth subsets S_j ⊆ F_5 × F_71, not necessarily equal. If the full product admits an ordered interval scheme then, by fixing all other slots, each S_j must be an acyclic one-depth code. The exact finite census in the parent packet gives |S_j|≤21, so m≤21^k. The total-width bound ≤2^k above applies to the full product without any restriction on its final interval widths. Thus the low moment is bounded by (21^(1−f)2^f)^k, strictly below the threshold (355^t)^k. This rules out all such balanced uncoupled products even with arbitrary nonlinear schedules of the final intervals.

Neither bound rules out genuine cross-digit correlated supports in the intervening depth range. No Lean or literature priority claim.
