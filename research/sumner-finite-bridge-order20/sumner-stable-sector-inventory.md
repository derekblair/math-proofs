# A closed product for stable Sumner degree sectors

Let \(R_j\) be the number of rooted oriented trees on \(j\) vertices. For a fixed deficit \(s\ge2\) and any \(n\ge2s-1\), the number of order-\(n\) orientation classes whose maximum leaf-parent opposite degree is exactly \(d=n-s\), modulo isomorphism and global reversal, equals
\[
 [z^{s-2}]\prod_{j\ge1}(1-z^j)^{-(R_j+R_{j+1})}.
\]
Summing these coefficients for deficits \(2\) through \(s\) counts the entire sector of maximum opposite degree at least \(n-s\).

A vertex witnessing \(d\) has undirected degree at least \(d+1\). The tree degree sum gives a unique such center, since \(2d>n-2\). Normalize the \(d\) arcs inward, reserving a single outward leaf. The inward count can equal the outward count only when \(n=2s-1\) and the entire tree is the balanced star. Its two sign choices have the same rooted multiset. Every tree in this sector therefore has a unique center and a normalized pair of rooted branch multisets.

Treat an inward singleton as the default for each of the \(d\) inward slots. A nonsingleton inward branch of size \(j+1\) spends \(j\) extra vertices and has \(R_{j+1}\) types. Their multiset contributes the factors with exponent \(R_{j+1}\). A branch in the residual outward forest has size \(j\) and has \(R_j\) types, contributing the factors with exponent \(R_j\). After the center, the \(d\) defaults, and the reserved outward leaf, exactly \(s-2\) extra vertices remain. At most \(s-2<d\) inward branches are nonsingletons, so the unused inward slots can always be filled by identical singletons. The outgoing forest has total order at most \(s-1\le d\), so the center has maximal counted direction \(d\). No other vertex can witness \(d\) by the degree-sum inequality. The construction and recovery are inverse, proving the formula.

The ordinary rooted-tree product is \(R(z)=z\prod_{j\ge1}(1-z^j)^{-2R_j}\), with two choices of root-edge orientation for each child type. The exact BigInt replay is [`sumner-stable-sector-inventory.js`](sumner-stable-sector-inventory.js). The product agrees with the independent parent-leaf incidence recurrence and the literal high-degree census on the verified deficits. It also gives the next three exact workload estimates.

| Deficit cutoff \(s\) | First stable order | Classes at exactly \(n-s\) | Classes at or above \(n-s\) |
|---:|---:|---:|---:|
| 9 | 17 | 43,504 | 54,230 |
| 10 | 19 | 222,633 | 276,863 |
| 11 | 21 | 1,146,611 | 1,423,474 |
| 12 | 23 | 5,942,178 | 7,365,652 |
| 13 | 25 | 30,950,745 | 38,316,397 |
| 14 | 27 | 161,950,107 | 200,266,504 |

The normalization allows a streaming literal certificate run at a stable base without keeping a table of every previously seen key. The rooted branch multiset enumerator itself must emit each multiset exactly once.


If \(I_r\) and \(O_r\) are the inward-excess and outward-forest product coefficients separately, then the number of stable exact-deficit \(s\) classes with outward forest order \(t\) is \(I_{s-1-t}O_{t-1}\). This predicts workload before generating any keys. At \(s=11\), the \(t=1\) shard has 654,628 of the 1,146,611 new classes. At \(s=12\), it has 3,366,058 of 5,942,178. A balanced parallel run needs to subdivide the \(t=1\) shard by inward forest choices.


## The immediately preceding order

For \(s\ge4\), let \(n=2s-2\) and \(d=s-2\). The exact number of degree-\(d\) classes is the stable coefficient at \(s\) minus three. The raw branch product again counts all centered normalizations because the \(s-2=d\) surplus vertices cannot require more than \(d\) nonsingleton slots. A raw key with a strictly larger maximum must have the larger witness at its chosen center: a separate larger witness would contribute at least \(d+(d+1)>n-2\) in the degree sum. At the chosen center the distinguished count is \(d\), so the only larger other direction is \(d+1\) at a degree-\((n-1)\) center. It is the unique mixed star rejected from the exact sector.

An equal sign tie at that center gives two directed degrees \(d,d\). It has \(2d\) incident branches and one extra vertex, so exactly one branch has order two. Which sign carries this branch gives two raw normalizations for each of its two internal orientations. Reversal identifies the four raw records in two pairs. If two different eligible centers exist, each has degree \(d+1\) by the degree sum. They are adjacent, with all other vertices leaves. Each has one minority leaf and their common edge must lie in both dominant groups. Reversal and exchange of the two centers give the same normalized rooted word, adding no duplicate. All other normalization choices are unique. Thus exactly one discarded key and two repeated keys explain the difference of three.

At the next open finite order under the published \(n-12\) theorem, \(n=22\), this gives 5,942,175 strict-degree-ten classes, and 7,365,649 at degree ten or above. The higher classes are covered by the \(n-11\) theorem. These are inventory counts, with the strict finite embedding task separate.
