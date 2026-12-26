# All zero-, two- and three-active count-13 slots excluded

Exact external computation excludes 16 more slots in the rank-seven
short side of the 25-point minimum-cut-eight, affine-rank-eight,
weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The normalized chart has no one-active slot.

For the two zero-active slots, write the inactive Walsh coefficient
as `V = -1 + 4R - 8T`, with Boolean `R,T` and `T ≤ R`.
Parseval forces `|R| + 2|T| = 96`, and the inverse-Walsh coefficient
at the origin is `|R|/8 - 7`. The chart there has sign −1, so the
origin can only be 0 or −1. The phase census leaves 210 possibilities,
all with `|R| = 48`, in two stabilizer orbits. For quota one, neither
orbit has a modular join match. For quota four, the two orbits give
4,960 matches and 4,158 exact local pins each. The signed-pin quotient
leaves 343 representatives. Both opposite-side implementations reject
all 343, and 256 direct Walsh controls pass.

For the 14 two- and three-active slots, fixing the active side yields
45 rooted representatives, 17,290 canonical phases, 20,826 lift branches
and 13,664 pins. The two phase enumerators agree on the first rooted
representative of each nonempty slot. The independent audit checks
2,936 direct Walsh controls and all quota counts. Both opposite-side
implementations reject all 14,424 calls.

With the [previous batches](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-SECOND.md),
114 of 266 representatives are excluded. This is exact external
computation, not Lean verification or a solution of the full open problem.

Concatenate the parts and base64-decode. Gzip SHA-256:
`4018136633d9f00b0808d1c31be5a804bc9c81244975d2f70117e47ebc7b44de`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The live computations and audits passed; a fresh combined archive replay
is pending.

- [Part 00](m25-r7-k13-p0p2p3-1312-part-00)

- [Part 01](m25-r7-k13-p0p2p3-1312-part-01)

- [Part 02](m25-r7-k13-p0p2p3-1312-part-02)

- [Part 03](m25-r7-k13-p0p2p3-1312-part-03)

- [Part 04](m25-r7-k13-p0p2p3-1312-part-04)
