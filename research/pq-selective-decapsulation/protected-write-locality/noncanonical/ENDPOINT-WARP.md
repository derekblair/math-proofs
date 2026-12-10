# Unique endpoints obstruct simple seams

This is a separate synthetic structural supplement to TRIANGULAR.md, not a 16-layer improvement or a real protocol. Use the same exact monotone single-use admission rule, one bit changed per admission, and no extra mutable admission state or no-op code changes.

## Raw first layer plus a globally unique terminal

Let b>=3 and write the protected word as b data bits and q other bits. Every *proper* first-layer subset, including initially empty, is represented by its raw bitmap and all other bits zero. The last admission may choose any permitted one-bit neighbor. Suppose the complete two-layer terminal has one physical code t for every history. Then t must be at Hamming distance 2b from the initial zero code; in particular width is at least 2b. This does NOT assume flag-only group decoding or a choice of predetermined disjoint flag regions.

Set u to all data bits one and all other bits zero. If a last admission sets its outstanding data bit, it reaches u. The second-layer code region from this specific start is a full b-face by unique-completion rigidity. It cannot free any data axis, because flipping just that axis from u hits a proper first-layer bitmap. Hence all b free axes are other bits, and t differs from the all-zero initial code in 2b bits.

Otherwise the last act cannot flip another data axis, because that would also hit an already assigned proper bitmap. For each possible last index i, take any reachable choice of sentinel g_i of an auxiliary bit flipped in lieu of its raw data bit. Its barrier origin is c_i=u XOR e_i XOR e_(g_i). The second-layer region from that specific origin must be the full b-face toward t. Every chosen sentinel g_i must still be set at t: otherwise its face contains the origin's entire data pattern with all flags zero (free coordinates may be set independently), colliding with the genuine proper first-layer predecessor of that original i. This argument applies to every choice of a reachable first-layer last history.

Let H_D be the changed data positions from u to t, and H_F its set auxiliary positions. The distance from c_i to t is
```
b = |H_D| + |H_F| - 2 * [i in H_D].
```
Thus all data positions are outside H_D or all are inside. If all are outside, t has all data ones, and exactly b auxiliary positions are set, giving displacement 2b as claimed.

If all are inside, t has all data zero and exactly two auxiliary positions set. Every rigid face from c_i has b-1 free data positions other than i, and the other flag as its last free axis. Near the terminal, flipping any such free axis back yields a code for a state with exactly one logical second-layer action missing. This label is well-defined globally at that physical code, independent of the start whose face contains it. Since b>=3 again, each pair of data positions occurs in some face (choose its last-index i outside that pair), so the b distinct data positions encode b distinct missing labels. In the face that omits data position i, the free auxiliary axis must encode the label assigned to i (all other labels already used). This forces b pairwise distinct auxiliary axes in the free sets, but there are only two flags. Contradiction. This endpoint rigidity needs global uniqueness but not flag-only group decoding. The general b+O(sqrt b) construction uses distinct group terminal codes, so it falls outside the global-uniqueness premise.

## Two exact shorter-terminal gadgets when assumptions are relaxed

* At b=2, width 4 and endpoint displacement 2 are possible even with the raw proper first layer. Last index i leaves its data bit zero and sets private flag i. The terminal is data 00 with both flags 1. Each second-layer face uses the other data bit (matching its own label) and the other flag (representing the absent data label). The two squares meet only at the common terminal. The b>=3 hypothesis above is necessary.
* At b=3, width 6 and endpoint displacement 4 are possible with noncanonical choices at a **proper** first-layer subset. The exact supplied table has 20 reachable physical states and one full terminal (integer 46), with four occupied Hamming neighbors. It does not have the raw proper first-layer layout: the phase-0 subset with bitmap 6 occurs at codes 18 and 20. This does not contradict the exact model above. The audited table stores physical representatives rather than any extra phase/history register.

Independent pad banks of width b-3 add to the width-3 gadget as in the earlier NONCANONICAL.md proof (one bank active per layer; delay the actual barrier until both core and pad complete). They add 2(b-3) to both width and endpoint distance: this gives a width-2b, distance-(2b-2) unique-terminal gadget at any b>=3, with (b+1) occupied neighbors at its terminal. The available neighboring degree alone allows a next b-wide layer at total width 2b+1; it does not guarantee that earlier physical regions avoid future collisions. No full 16-layer placement is established.

## Duplicate milestones on any long canonical-like segment

In a general exact noncanonical implementation, if a run of consecutive b-wide layers has unique physical completions at all its ending milestones, start from any one reachable initial code of that run. Apply unique-completion rigidity at each layer in turn. Its entire semantic state graph is then canonically embedded within the run; different physical regions cannot share codes of different ideals. Consequently at width at most 2b there must be a multiply represented ending milestone in every 4 consecutive layers; at width at most 2b+1 there must be one in every 8, by the canonical obstructions in PROOF.md. The disjoint-window consequence is at least floor(m/4) or floor(m/8) duplicated milestones, respectively. This is a necessary condition, not a construction or a sharper exact global threshold at 16 by 32.

## Replay

Run python3 -B endpoint_warp.py. The complete tables are checked against independent global prerequisites; a valid chosen neighbor exists at every physical representation and operation, all ideals are reached, and the full physical terminal is unique. WarpSeed.lean also checks the width-3 exact local lift and sole terminal in ordinary Lean 4.27.0 (standard axioms only). Generic endpoint theorem, padding, and milestone count are written mathematics, not an end-to-end Lean formalization.
