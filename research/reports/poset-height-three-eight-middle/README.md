# Height-three interval orders with at most eight middle elements

Every finite non-chain interval order of height exactly three with at most eight middle elements has a 1/3–2/3-balanced incomparable pair. This is a written reduction plus an exhaustive exact integer verification of the remaining canonical orders. The unrestricted interval-order and 1/3–2/3 conjectures remain open. The adjacent Lean theorem handles all orders that meet the improved magnitude threshold, not this entire finite case split.

## Why these finite cases suffice

Canonical coordinates can be constructed from any finite interval representation by ranking distinct predecessor sets (verified in the adjacent Lean report). If two labels have identical coordinates, they are twins and are 1/2-balanced by swapping them. Thus consider twin-free canonical coordinates. Height three means the set of s middle intervals has a common point. Its greatest left endpoint a and least right endpoint b obey a≤b. Minima have coordinates [1,r], maximal nonminima have [l,m], and only [1,m] may be isolated. A nonempty middle set ensures a three-element chain, and its common point precludes a four-element chain.

A singleton-separator gives a balanced pair, so the enumerate-only residual must satisfy the sharper two-band obstruction from the adjacent report:
`R=m−a−1≤floor((2s+1)/3)`, `L=b−2≤floor((2s+1)/3)`, and hence `m≤2floor((2s+1)/3)+3`. These cuts explain both the finite magnitude search and the individual bounds used by the enumerator. Within each admissible m,a,b, enumerate every set of exactly s middle coordinates in [2,a]×[b,m−1] that attains a,b.

Canonicity forces any minimum at a right endpoint not supplied by a middle interval and any maximum at a left endpoint not supplied by a middle interval. In the right band there is exactly one maximum starting at each index beyond a. Its consecutive pairs would be balanced if an intervening right endpoint occurred exactly once. Thus each right-band endpoint must have at least one middle end there and, if it has exactly one, the corresponding minimum is forced. The reflected statement forces additional maxima in the left band. Two consecutive forced minima in the right band (or forced maxima in the left band) already give a singleton separator, so may be discarded. All other allowed minima and maxima, and the possible isolated label [1,m], are independently enumerated.

Discard chains and any set with a singleton witness. The chain check compares consecutive coordinates in lexicographic order, which is an extension whenever every such adjacency is comparable; transitivity then makes the order a chain. The singleton search checks equal-left and consecutive right (or equal-right and consecutive left), with the relevant endpoint occupied once. Nonconsecutive endpoints cannot be a singleton difference by canonicity. This leaves exactly the following residual orders.

| Middle elements | Residual nonchains |
|---:|---:|
| 1 | 1 |
| 2 | 1 |
| 3 | 0 |
| 4 | 4 |
| 5 | 14 |
| 6 | 80 |
| 7 | 649 |
| 8 | 6,246 |
| **Total** | **6,995** |

## Exact certificates and replay

Each row in the compressed certificate supplies the coordinate set, the oriented incomparable pair, the number of extensions putting the first member before the second, and the total number of extensions. The original Python dynamic program computes ideal-prefix and suffix counts, then charges each extension to its unique transition inserting the first member while the second is absent. The independent C++ replay deletes sinks instead and obtains the oriented numerator by adding the pair's precedence arc. Integer counts are exact and fit in 128 bits for these fixtures; the largest fixture has 26 labels. The separate Python loader checks canonical surjectivity, geometry, no duplicates or singleton witnesses, incomparability, and the exact inequalities total ≤ 3·numerator ≤ 2·total.

From this directory:

```sh
gzip -dc certificates.log.gz > certificates.log
c++ -std=c++17 -O2 verify.cpp -o verify-pairs
python3 load.py certificates.log | ./verify-pairs
python3 compressed.py > regenerated.log  # complete exhaustive residual generation; may take tens of minutes
python3 load.py regenerated.log | ./verify-pairs
```

The saved compressed certificate is not necessary if regenerating. The original exhaustive run and the independent count replay are documented separately; the latter is not a second full enumeration. No priority claim.
