# At distance 158, 35 or more spectral points require a minimum cut of at least ten

This is an exclusion in the weight-136, rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). Distance 158 gives m+w=43, so a spectral size m≥35 has correction budget w≤8. The [previous bound](RANK-EIGHT-D158-THIRTY-FIVE-OR-MORE-POINTS-MINIMUM-AT-LEAST-NINE.md) excludes cuts smaller than nine. Here size nine is also impossible. This is a mathematical reduction and exact integer replay, not a Lean proof or a solution of the original conjecture.

## Short shape and budget census

The scalar and exact three-moment filters enumerate all signed affine-basis shapes. In the budget w≤8, only ranks six and seven remain. At rank six the weight-66 cases force zero support-half corrections. Both off-hull members of an interior radical pair need a nonzero signed support average. For a transverse radical the low scalar residue is 0 and the high one 2 modulo four, forcing odd support count. So weight 66 is impossible. At weight 78 the only possibility is k=8, no zero-centered corrections, and support count at most two. An interior radical would require two sites with equal low labels and the same centered sign, which cancel off the hull. A transverse radical requires one site on support. The dyadic paired-palette scan of all 1,211 normalized weight-78 charts rules this out: 47,229 possible support anchors, 525 nonempty menus, and zero valid projections.

That leaves four signed affine classes: rank six with centered weight 72, and rank seven with weights 81, 84 and 90. Compute the space of affine dependency masks on the nine sites and the sign parity functional on that space. At rank six there are two independent masks; their four membership-type counts, up to mask basis change, together with the parity functional determine the signed affine class. At rank seven there is only one mask, and its size and sign parity determine the class.

## Exact small correction search

After recentering the maximum short Walsh coefficient and taking it positive, its scalar equation fixes the correction sign counts. Thus the six remaining (rank, weight, correction-count) tests require either all positive corrections or just one negative correction. The modulo-four equation T≡2−A fixes their total XOR, obtained from the seven coordinate Walsh residues. Enumerate two disjoint halves of the signed correction set, matching their XORs. Membership bitsets enforce the exact palette at all 128 frequencies. Then check the quadratic rank of the sign phase and signed pins.

| Rank | Centered weight | Correction count | Paired assignments | Valid signed pins |
|---|---:|---:|---:|---:|
| 6 | 72 | 6 | 5,383,584 | 0 |
| 6 | 72 | 8 | 24,905,664 | 1,741,824 |
| 7 | 81 | 7 | 21,400,810 | 49,320 |
| 7 | 84 | 6 | 5,869,304 | 0 |
| 7 | 84 | 8 | 72,424,240 | 30,720 |
| 7 | 90 | 8 | 44,842,860 | 0 |

At weight 84 with eight corrections no signed pin has sufficient opposite capacity at budget eight. The weight-81 candidates reduce to one orbit that requires one opposite-mean test. The rank-six, weight-72, eight-correction pins reduce to fourteen orbits under the exact low linear stabilizer and high affine shears. At budget eight they require fourteen opposite-mean tests. All fifteen tests fail. The same argument for budgets at most six needs only the two already sterile six-correction rows.

Decode and extract [the source-only exact replay](w136-large-d158-min9-w8-complete-0146.tar.gz.b64), then run `bash replay.sh` with Python 3 and C++20. It regenerates every census and opposite test. No ten-cut or larger case is addressed here.
