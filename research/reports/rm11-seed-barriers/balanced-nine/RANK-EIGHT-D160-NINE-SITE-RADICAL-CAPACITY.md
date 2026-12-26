# A radical-half bound removes the weight-99 nine-site templates

This is a necessary correlation bound for the remaining full-rank nine-site cases at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is an exact small computation, not a Lean proof.

Write X for the correction positions, a for the centered inverse row, and x₀ for the XOR of its nonzero positions, which must also equal the XOR of X. The phase modulo sixteen decomposes into a baseline quadratic with polar matrix B, plus the second binary digit of the negative correction count. This digit is the sum modulo two of pairwise products of the individual affine sign bits. Its polar matrix is the sum of xxᵀ over X, plus x₀x₀ᵀ (the two diagonals cancel). For a proposed radical r this gives the exact requirement
```
XOR {x in X : x·r = 1} = Br + x₀(x₀·r).
```
The even-half XOR differs from this by x₀. Also, the cardinality parity in the odd half is x₀·r, and in the even half it is k minus that parity. Any correction in the opposite Walsh-support half lies at a nonzero position of a.

For every candidate half, compute the least number of its nonzero a positions giving the required XOR and cardinality parity. The replay uses shortest paths on the 256 states consisting of a seven-bit XOR and one parity bit. Each permitted position adds its mask and toggles the parity. A shortest path cannot use a position twice; if it did, deleting both uses would leave the same endpoint. Thus the resulting distance is an exact lower bound on the number of corrections in that half. Subtract it from the number of centered zeros there to upper-bound opposite correlation. The replay tries both allowable parity constants and every nonzero radical.

| Centered weight | Upper correlation for counts 10–15 whenever its scalar template is possible |
|---:|---:|
|72|34|
|81|28|
|84|28|
|87|26|
|90|24|
|99|20|

For fifteen flips, the requirement on a nine-site side is 2k+2(w−96)/3+4p. This excludes weight 99 at counts 13 and 15 even before pair budgets; it also excludes p≥1 at weight 90 and count 14. The same local bound applies to smaller flip counts, with their stronger required correlation. In particular the thirteen-flip count-13 weight-99 template is excluded.

```bash
python3 exploratory/rank-eight-d160-size9-radical-capacity.py
```
