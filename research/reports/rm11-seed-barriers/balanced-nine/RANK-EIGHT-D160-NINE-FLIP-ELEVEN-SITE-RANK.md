# Nine-flip eleven-site sides need full affine rank

This is a partial exact result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification. In the selected short directions with at most one collapsed pair, the [deficient hull replay](RANK-EIGHT-D160-NINE-FLIP-DEFICIENT-HULLS.md) excluded ranks four and six on eleven sites. Distinct eleven sites require rank at least four. The previously unchecked rank five is now excluded by the local scalar and moment screen, independently of any opposite means.

## Basis-only enumeration

For m signed affine sites of rank r, represent the relations by a rank-d matrix with d=m−r−1. Its columns form a multiset in F₂ᵈ, and there is at least one column basis. Normalize that basis to the d units. The parity of every relation row fixes the last remaining column as the XOR of all the others. Require every nonzero row combination to have weight at least four. Only row combinations of Hamming weight one or two need checking: the unit columns already give all the others weight at least three, and all weights are even. This describes exactly the allowable unsigned column multisets in this normalization.

Instead of enumerating the full linear group, choose each possible basis from distinct nonzero columns of a multiset and map it to the unit vectors in every order. Every linear map taking it to another normalized multiset occurs in this enumeration, since the inverse images of the unit columns form one of those bases. Mark all resulting normalized multisets. The maps taking a representative back to itself are exactly its stabilizer; use their action on sign syndromes and reconstruct signed affine points from the orthogonal code. The replay agrees byte-for-byte after sorting with the earlier 61-row ten-site rank-five and 592-row twelve-site full-rank banks.

| Sites | Rank | Unsigned orbits | Signed orbits |
|---:|---:|---:|---:|
|11|5|14|122|
|12|6|69|759|

At size eleven the 122 rank-five rows have no admissible local count. The deficient-rank palette excludes odd counts and counts below six; with nine total flips the two remaining counts are six and eight. The exact scalar and moment screen gives zero for both. No statement about the size-twelve rank-six replays is made here.

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-basis-only-relation-bank.py 11 5 |
python3 rank-eight-d160-w9-larger-deficient-screen.py 11 5
python3 rank-eight-d160-basis-only-relation-bank.py 12 6
```
