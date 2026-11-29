# Every single-defect fiber can be odd: minimal obstructions and an infinite family

This disproves the **auxiliary some-even-fiber assertion**, not Sheehan's conjecture. In fact, the displayed graphs have explicit Hamilton cycles other than their marked one. The previous census and rainbow-compression proof established the auxiliary assertion through order 15. The first counterexamples have order 17.

Let a simple 4-regular graph consist of a marked Hamilton cycle R and exactly three odd complementary cycles. For each edge uv of R crossing between distinct complementary cycles, and each z in the third complementary cycle, take R plus the three unique near-perfect cycle matchings exposing u, v, z. Its *fiber count* is the number of Hamilton cycles containing uv. The auxiliary assertion asks whether some fiber count is even. The original cycle is counted in every fiber.

## Exact counterexamples at the first possible order

Take red cyclic order 0,1,…,16 and green cycles
- (0,2,4),
- (7,9,11),
- (1,5,16,12,6,10,15,8,14,3,13).

All 36 fiber counts are three, except for the middle exposure in each of the rows for red edges 4–5 and 6–7, which gives seven. The list of exposures within each row follows the order of the unused green triangle above. A second Hamilton cycle in the full 4-regular graph is (0,1,2,3,4,5,6,7,8,9,11,10,15,14,13,12,16), closed back to 0.

The second (3,3,11) wiring and one (3,5,9) wiring are specified in the replay, with full tables of 36 and 42 counts. All three full tables and alternative-cycle certificates are checked by Lean kernel evaluation, without native compilation. The executable enumerates the red crossing uv, pairs consecutive vertices after each exposure, and counts oriented spanning paths starting with u,v and returning to u. Each undirected Hamilton cycle using the labeled uv edge has exactly one orientation starting u,v, so it is counted once.

The C++ extension of the exhaustive search to order 17 exits a wiring as soon as it sees an even count. It checked the following compatible no-rainbow wirings, using the same red dihedral/color-word normalization as at orders at most 15. No claim is made about counts of pairwise nonisomorphic unmarked graphs.

| Odd complementary lengths | Color representatives | Green wirings tested | All-odd wirings |
|---|---:|---:|---:|
| 3,3,11 | 20 | 12,126,000 | 2 |
| 3,5,9 | 102 | 1,554,280 | 1 |
| 3,7,7 | 47 | 400,332 | 0 |
| 5,5,7 | 759 | 621,577 | 0 |

Rainbow red triples always give an even fiber by the earlier argument. The compiled census is not itself Lean-verified.

## Order 19: the other odd residue class

Keep the same green triangles, and replace vertex order on the red cycle by
0,1,…,13,17,18,14,15,16. Take the long green cycle
(3,14,8,15,10,6,17,12,18,16,5,1,13).
All 36 fiber counts are odd, independently verified by Python and the Lean kernel. Row 0–1 again has each count equal to three. This witness was found by a heuristic search; no full order-19 census is claimed.

## All odd orders starting at 17, with all 36 counts preserved exactly

Choose any of the two (3,3,11) seeds or the (3,3,13) seed. The two triangles have no mutual red crossing. Every crossing therefore involves the long green cycle, and the exposed vertex in that long cycle is always a red neighbor of one of the triangles. In particular vertex w=14, whose two red neighbors are long-cycle members, is never exposed.

Replace w in red order by an odd path of new vertices in the order 0,1,…,k−1 (these are local labels). Replace w in the long green cycle by another path on exactly the same vertices, in order (1,3,0,4,2) for k=5 or (1,3,0,4,6,2,5) for k=7. Connect the path ends to the respective old two outside neighbors. The red and green paths share no edge, the four old neighbors are distinct, and this creates a simple 4-regular graph with the same two triangles and an odd long green cycle.

No red crossing is introduced or removed, and each permitted third-cycle exposure is still in the same remaining triangle. In the near-perfect matching of the long cycle, each exposure lies outside the block. Since k is odd, the old matched edge incident with w still chooses the same outside green neighbor. Precisely one green attachment survives, at the corresponding green path end. The unused k−1 block vertices are matched consecutively along the green path away from that end. After the replacement, the fiber has a cut of exactly three edges around the block: two red attachments and one green attachment. Both sides of this cut are nonempty. A Hamilton cycle crosses a cut positively and evenly, so it uses exactly two attachments. The segment through the block is a spanning path between the corresponding two ports; another internal component would be a disjoint cycle and is impossible.

For each of the two green attachment phases and each of the three port pairs there is **exactly one** internal spanning path, for both block sizes. The twelve exact integer counts and both red/green edge-disjointness checks are small kernel calculations, and the independent Python enumeration obtains the same all-ones tables. Consequently contracting the unique spanning path to w is a bijection between Hamilton cycles in the old and new fiber, preserving the specified red crossing edge. It preserves all 36 integer counts, not only their parity.

Every new block vertex is still in the long green cycle with two red neighbors there. The replacement may be repeated indefinitely, each time adding four or six vertices. Starting at 17 and 19 and repeatedly using the five-vertex substitution gives **every odd order at least 17**, a sharp threshold. Both residue classes are checked in Lean. Since each of the three seeds for the lift has a fiber of count three, every replacement preserves that count, proving that every example has alternate Hamilton cycles. The full infinite graph proof is written, not end-to-end Lean-formalized.

## Replay

- `python3 check-all-odd-17.py`: literal independent checks of all three seeds and both block sizes.
- `python3 check-all-odd-19.py`: independent exact order-19 check.
- `python3 independent-active-runs.py`: alternate algorithm based on active red runs, checked on 366 exact counts.
- `python3 replay-transparent-lifts.py`: checks literal equality of the entire 36-count table across several replacements from all three triangle seeds.
- `g++ -O3 -std=c++20 parity-census-order17.cpp -o census17 && ./census17`: complete four-row census.
- `lake env lean AllOddFibres.lean` and `lake env lean TransparentSubstitution.lean` in the repository's Mathlib environment: exact seed and local gadget certificates.

[Thomason's parity theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) supplies the earlier rainbow case. [Liu–Liu–Ning](https://arxiv.org/abs/2611.06985) addresses regular degrees at least 17 and does not settle the underlying 4-regular conjecture. Direct Google results were unavailable for the latest novelty recheck; indexed primary-source searches were performed. No first-discovery claim for the broader conjecture is made.
