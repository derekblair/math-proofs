# Tokushige length 29: exact multi-light phase complement and cutoff audit

This is **only** a combinatorial census of the currently documented exclusions, not a new feasibility proof. Baseline uses exact all-heavy and exactly-one-light coverage and the following two disjoint exclusion mechanisms for L>=2:
1. Light twins: at least two rows have every incident margin light, equivalently at least two isolated vertices of the heavy-edge graph. The all-light case is already included; do not count it twice.
2. Dense zero not already in twins: no P/N edges and L=2 or 3. These are the exact eligible >=2L cases of the prior dense-zero control. Its L=0 and L=1 cases are already in the corresponding complete unions.

Neither mechanism establishes a general “mixed margin” exclusion. For instance phase 3310000000 has exactly two L edges incident with row 0, one P edge and seven Z edges; the heavy graph has no isolates, and the P edge prevents inclusion in the dense-zero proof. This is a raw margin-pattern representative, not a claim there is an actual profile realizing it. At larger L, the heavy graph consisting of a path on three vertices and a separate edge also has no isolates and is not a twin case.

## Exact complement

Represent signed phases by ten codes ordered lexicographically by row pair, with 3=L and 0,1,2=Z,P,N. Enumerate every signed S5 orbit exactly once in ascending base-four code. For each, compute the ordinary heavy graph and canonicalize its ten-bit edge mask under all 120 row permutations (minimum integer mask); record its number of isolated vertices and the exact phase orbit size. Independently require raw counts in each (L,skew) bin to equal C(10,L) C(10-L,skew) 2^skew.

The full roster covers 3,880 orbits / 792,697 raw patterns with L>=2, across 32 canonical heavy graphs. Light twins removes 13 orbits / 571 raw, including all-light. Dense-zero additionally removes 6 orbits / 165 raw. Thus 3,861 orbits / 791,961 raw patterns remain outside these exclusions, across 28 canonical heavy graphs.

| L | all orbits | all raw | excluded by twins | excluded by dense-Z | remaining orbits | remaining raw |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 1398 | 295245 | 0 | 2 | 1396 | 295200 |
| 3 | 1246 | 262440 | 0 | 4 | 1242 | 262320 |
| 4 | 758 | 153090 | 0 | 0 | 758 | 153090 |
| 5 | 326 | 61236 | 0 | 0 | 326 | 61236 |
| 6 | 112 | 17010 | 0 | 0 | 112 | 17010 |
| 7 | 30 | 3240 | 6 | 0 | 24 | 2970 |
| 8 | 7 | 405 | 4 | 0 | 3 | 135 |
| 9 | 2 | 30 | 2 | 0 | 0 | 0 |
| 10 | 1 | 1 | 1 | 0 | 0 | 0 |

The full serialized artifact gives every orbit signature and per-(heavy graph,skew) counts, not only these marginals. “Remaining” means not excluded by the exact documented packets, not physically feasible or known irreducible.

The smallest clean next finite tranche with only two L and at least one skew is L=2,B=1: six entirely uncovered orbits / 720 raw. Canonical heavy masks 255 and 495 correspond to adjacent and disjoint L edges. Exact codes 3310000000, 3300100000, 3030100000, 0033100000, 1030300000, 0031300000. This census itself does not run any of their feasibility searches.

## Cutoff implication

At pinned PR 300 head c148156e5ca428d2b45217b58e4bc787ce79a198, the all-heavy, light-twins, all-light, old cutoff-85 and semantic-lift proof texts match the premises above. Twin exclusion has the precise two-isolate scope; it does not force a larger graph to avoid disjoint or adjacent mixed L edges. There is no margin-class pigeonhole contradiction on the remaining raw roster from these premises.

The established 85 derives from the exhaustive five-row length-30 exclusion: any larger five-row irreducible profile would contain a 30-column subset, contradicting its neutral-block obstruction. In any six-row irreducible profile, slice on one fixed pair difference; within a slice the two rows differ by a constant, so a neutral block from the five representative rows would be neutral in all six. Each of the three slices then has at most 29 columns, total at most 87, hence at most 85 in class 1 modulo 3. The identical valid implication from a hypothetical **full length-29 exclusion** would give slice cap 28, total 84, hence at most 82. The missing multi-light strata prevent invoking that premise. Both caps are reductions, not existence below the cap or full first-six. The conditional Lean semantic lift requires both the deletion/cap hypothesis and bounded feasibility before it proves all-length existence, and these computer-assisted combinatorial exclusions do not become Lean theorems by composition alone.

## Replay

Portable Node census tokushige-29-multi-light-complement-census.js SHA 789e940ea751c8b2789f48ba377c2e53282acd87f4877a7f5502797f575c133e; exact full log 203436 bytes SHA e26a15985311ecaf06857bed80d90b341f5e8b0172ea7ea16ee5731227493077. Concatenate these parts in order with no inserted separator:

- tokushige-29-multi-light-complement-census-part0.log: SHA 4fd2ee3485d8537edfc3cec882e7937860e8c5fb632368d23f5533632beb4c53, 20000 bytes.
- tokushige-29-multi-light-complement-census-part1.log: SHA 0c74f1cc4db9b80d698236fe53ac263b99065217572c635e31de74d3038872aa, 20000 bytes.
- tokushige-29-multi-light-complement-census-part2.log: SHA ee20d452a3d25eae73cc1d5199ba78b3dbb031b77e867dfe2ae23cb4efea037c, 20000 bytes.
- tokushige-29-multi-light-complement-census-part3.log: SHA 4a030dbd892262484969b66af800f1bf2fbf03df65f59e08490f3064370bc09a, 20000 bytes.
- tokushige-29-multi-light-complement-census-part4.log: SHA 8f53dda8cfc9e30d3abddf0905450a7de967b31434196916a55546e94a4d793a, 20000 bytes.
- tokushige-29-multi-light-complement-census-part5.log: SHA d2582e16bd2329a4120c6a45b4e142d139444c5a1f7a82a4e80f1f3757ae1f7e, 20000 bytes.
- tokushige-29-multi-light-complement-census-part6.log: SHA c98607ed56c841a85f341e7ca63dbdffadf990eb151ccdc9a5e69618030b800f, 20000 bytes.
- tokushige-29-multi-light-complement-census-part7.log: SHA 53d0c30665d3fbf331da3c36e4b508846f65e71fc113eba4f3f3bcca8991f497, 20000 bytes.
- tokushige-29-multi-light-complement-census-part8.log: SHA 8c0a5b0d8a687cea6597102f6942c9f333860c8b4816089dfbbb94ece52f9c45, 20000 bytes.
- tokushige-29-multi-light-complement-census-part9.log: SHA 49ea4fe809e0b7cfcf9edec449c80ccabc402c4a591e61863dbf93dcd9447844, 20000 bytes.
- tokushige-29-multi-light-complement-census-part10.log: SHA 2bd91f8272bb5cf57483cf52a255a461b1fb2a937a6c57db0aa89077f10f098d, 3436 bytes.
