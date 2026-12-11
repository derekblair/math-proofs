# The odd spatial supports must be pairwise distinct

In the rank-five minimum-ten, 31-point subcase of the weight-136, half-distance-158 reduction, the three five-site supports after XOR-zero normalization are now required to be pairwise distinct. The case of all three equal was [ruled out separately](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-EQUAL-ODD-SPATIAL.md). This note excludes exactly two equal across all six short signed orbits. The pairwise-distinct case, other cut ranks and the original open problem remain.

## Repeated-pair exhaustion

Permute the three odd quotient labels so that the repeated spatial support comes first and second. This is an allowed linear map in the quotient, preserving the short label and the even label. The repeated support lies in the [662 projected first-cell representatives](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-EQUAL-ODD-SPATIAL.md), by applying the same short stabilizer to both occurrences. The third support ranges over every other five-site XOR-zero support. The first two signs can be sorted since interchanging those label positions does not change their common support, while the third signs remain independently chosen. Each odd signing has at most two negative sites; the even signing is unrestricted.

For a tangent frequency with unsigned values $(a,a,b,d)$ the maximum of the four absolute opposite values is
[
 \max(2|a|+|b+d|, |b-d|).
]
The first two quotient values are $2a\pm(b+d)$ up to sign and the other two are $\pm(b-d)$. Hence the allowed even values at that frequency are explicit. Discard a choice of the repeated and third support if any frequency has no allowed local even value. As in the common-support case, for each remaining support choice enumerate signings and use the [pressure table](odd-triple-pressure.py) to optimistically minimize over even residues independently at all frequencies. The table was checked for all 81 signed input tuples (three odd values and the short value), plus 300 packed controls. For the pressure survivors, test **all** six-site even supports against actual unsigned Walsh values, then all 64 signings of each surviving even support.

| Short support / negative mask | Repeated roots, before local screen | Pressure-compatible third supports, summed over repeated roots | Full signed comparisons |
|---|---:|---:|---:|
| 0003033f / 00000000 | 22 | 355 | 3,510,640,000 |
| 000f8117 / 00008000 | 30 | 0 | 0 |
| 0003035f / 00020200 | 247 | 744 | 606,156,928 |
| 0003059f / 00000080 | 188 | 0 | 0 |
| 00031557 / 00001440 | 103 | 521 | 365,888,896 |
| 00178117 / 00008000 | 72 | 366 | 109,837,760 |

No signing passes. The [recorded replay](two-repeat-signed.log) accounts for 4,592,523,584 signed comparisons, including 70,103 separate scalar zero-count checks. These are counts over the representative search roster; they are not counts of distinct global configurations. The cases with no signed comparisons have no locally admissible repeated support. As before, the smallest zero count explicitly seen in the evaluated survivors (24) is not a lower bound for configurations filtered earlier by pressure.

The [standalone source](two-repeat-signed.cpp) and [driver](replay-two-repeat.sh) reproduce the checks. Use `EXTRA_CXXFLAGS=-march=native bash replay-two-repeat.sh | diff - two-repeat-signed.log` if the compiler supports that option. This is an exact external enumeration, not an end-to-end Lean proof.

## Next: a necessary query on the third support

For separate first and second odd signed Fourier supports $A,B$, and nonzero short frequencies $U$, the relaxed pressure of a third odd support $C$ is additive in its bits. The unavoidable baseline is
[
 D=2|U\cap(A\mathbin{\triangle}B)|+|U\cap A\cap B|.
]
There is one ideal bit vector $I=A\cap B$. Differences from $I$ cost one on $U\cap A\cap B$, two on $((\overline U)\cap(A\cup B))\cup(U\setminus(A\cup B))$, and zero elsewhere. Thus the remaining budget for a weighted nearest-neighbor query on $C$ is exactly $12-D$. The [prototype](weighted-third-pressure.py) checks all 16 local cases and compares 120 weighted-trie queries with brute force on 8,000 support keys. This query is only a necessary screen: complete signed values and even spatial consistency still matter. No result for pairwise distinct supports or for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4) follows from it alone.
