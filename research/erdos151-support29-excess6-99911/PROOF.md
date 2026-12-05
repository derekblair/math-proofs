# No selected support-29 core has exceptional degrees 9,9,9,11

Use the same K4-free order-62 ambient graph, maximum degree twelve, no-free-13, and edge-minimal triangle-Ramsey core setup as the [pinned support-29 local sieve](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md). For a core of support 29, with three degree-nine exceptions and one degree-eleven exception, the surplus is six. This packet excludes that entire roster. No other roster or whole order-62 theorem is asserted.

## 1. Stronger degree-nine restriction and projected exceptional statuses

The exact local refinement uses Δ=6−2(f−8) and reproduces 7/4/19/61/86 chart counts at f=8/9/10/11/12, as in the earlier 9,9,12 packet (manifest 6963f15afde5d71bd2f0bc8d04876925d7a5e35e19a70e06c0a9a1e5b8119d76). In all four degree-nine charts the high slots form an independent set; the h/l signatures are (2,1), (2,1), (2,3), (3,0). Call an F-edge high, mid, or low when its F-codegree is four, three, or two.

Each ordinary high-bearing vertex has exactly two highs, and their two common link-neighbors are both low slots, its two sent bridges. A reciprocal bridge would have two witnesses whose high slots include both its ends, adjacent to each other. Both witnesses must therefore have degree at least ten: ordinary and degree-nine high slots are independent. Here only one such exceptional vertex exists, hence ordinary sent bridges are all nonreciprocal. Since a P-group (two exceptional high parents) contains a degree-nine parent, its size is at most three.

Unlike the earlier 9,9,12 runner, initially specify only H[E], the graph of high edges induced on the four exceptions. A zero in that bit word means only “not high,” not “nonadjacent”; mid and low exceptional edges remain possible and are accounted for respectively at chart closure or as ordinary incoming bridges/spare lows. When an actual P-group on a pair of exceptional parents is present, its two parents are forced F-nonadjacent. Every pair of high neighbors of a degree-nine center is also forced F-nonadjacent, exactly as the chart permits. Canonicalize the exceptional high masks only under permuting the three degree-nine labels, leaving the degree-eleven exception fixed. The independent status verifier obtains all 20 such orbits by direct enumeration and checks exact equality of the replay words, including empty projected extensions.

## 2. Exhaustive high bounds and all subsequent completions

Let x count high edges internal to the exceptions; classify other high-bearing vertices by P,Q,R as before (two, one, zero exceptional high neighbors). Then
```
H = 2P + 3Q/2 + R + x,
2P + Q + 2x ≤ 20,
B = 2(P+Q+R) ≤ L ≤ H,
H−L ≡ 0 mod 3,  hence Q/2 + R ≤ x.
```
The high capacity is 3+3+3+11. The number B counts distinct ordinary sent bridges. Low count and congruence follow as in the pinned theorem and the surplus-six predecessor; crucially B does NOT count any unknown exceptional low unless explicitly realized as a sent ordinary edge, which cannot be internal to the exceptions. With x≤6 there is at most one R-only cycle, as all ordinary high-only cycles have length at least four. Every other high component in the ordinary Q/R graph is a path with Q endpoints and R interiors. Enumerate all path-size lists in nondecreasing order, and all degree-feasible exceptional labels at Q endpoints; sort endpoints and equal-length paths lexicographically, preserving every topological type up to relabeling. Enforce chart-admissible high-degree sets for the exceptions. Same-parent adjacent Q endpoints at a degree-nine center are impossible by high-slot independence. In particular a P-type may share its high pair with another degree-nine center; this can occur without any reciprocal edge. The sealed source does not prune such sharing.

The packet grammar and exact signed typed completion are as in the 9,9,12 source, except that any low not sent by an ordinary vertex counts in the spare graph, including a low wholly inside the exceptions. Unknown mid edges are allowed in the typed completion. Thus the high-only projection does not omit either low or mid statuses. For each L, add all ordinary bridges/forced witnesses and every simple spare graph of specified degrees. For seed-width accounting, put u=P+Q+R; the displayed bound gives u≤10. Then H=u+(sum exceptional high degrees)/2 and the anonymous extra low-bearing vertices number at most L−u≤10 as they each consume at least two low incidences. The total seed width is at most 24. The exact completion limit is 29; no numerical cap was reached on this instance.

## 3. Replay

Both packet orders enumerate 4,884 normalized high-skeleton rows and agree on the 213 full signed words. The 105 exact fixed-exception signed-isomorphism representatives are rejected in both completion modes: 4,455 / 4,460 visits, max width 19 / 18, zero cap prunes and zero all-centers-closed subbranches. The Fano flag reconstruction is a positive exact control in each mode.

```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
unset MODES NOCOMPLETE STATUS
node control.js | diff -u REPLAY.log -
node roster.js < REPLAY.log | diff -u ROSTER.log -
```

Node v24.22.3. This is written graph theory and exact finite replay, not end-to-end Lean.
