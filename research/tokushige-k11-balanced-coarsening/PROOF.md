# Balanced refinements transfer the tail certificate to coarser pools

This proves a certificate transfer and applies it to the existing dimension-34 atlas. The covered disjoint total reaches 107,086,419 of 118,030,185 normalized nine-part profiles (over 90%). The remaining 10,943,766 profiles lie on 1,526 size shapes. The full k=11 case remains open. The new atlas is not Lean-verified; its earlier residue phase existence lemma was kernel-verified separately.

## Balanced refinement at any fixed phase

A balanced histogram on b coordinates contains floor(b/3) of each color and an extra unit in any chosen b mod 3 distinct colors. Split b into any positive chunk sizes. A balanced histogram on each chunk can be chosen so their sum is the prescribed balanced histogram of the whole block. The integer base contributions are uniform already; match excesses in these steps:
1. Pair a remainder-one chunk and a remainder-two chunk, choosing complementary extra-color sets. They give one unit of each color.
2. Among chunks of either residue that remain, group triples. Three remainder-one chunks use each extra color once; three remainder-two chunks omit each color once. Both give uniform contributions.
3. There are at most two chunks of one residue type remaining. For one chunk, choose the prescribed extra subset. Two remainder-one chunks can use the two desired distinct colors. Two remainder-two chunks omit the two colors other than the prescribed extra color, so they give one unit of every color plus the one prescribed extra unit.

The phases allowed in the prior atlas are exactly these choices (on three colors any pair of extra colors arises by rotation). Partition positions arbitrarily within the chosen coarse block into chunks of the desired sizes, and use these balanced histograms. The resulting finer pool is a subset of the specified coarse balanced pool, including when the latter mixes original normalized signature types.

## Tail property and the prefix

Of the 626 pinned ordinary tails in the preceding proof, each comes with a strict upper bound on failures for ranks four onward, for any later centers and for any chosen phases. Consequently every refinement witness from a coarse block-size shape T into any one of these 626 produces at least one tail-valid assignment inside every prescribed balanced pool of T. This does **not** treat a prefix-certified source shape or a successful whole-pattern merge as itself a new exact bound on tail failures.

For an original homogeneous size shape T, the earlier exact normalized residue bands guarantee balanced phases so that all words in that pool pass the first three bands. Directly apply refinement when T is in the closure. Otherwise, if any singleton can be merged into another slot to give a shape in the closure, the exact directional lemma guarantees a robust prefix on that coarser pool, and the same refinement finishes the tail without changing the prefix. A single pass of these alternatives suffices for the stated finite count; no repeated robustness prediction is used.

## Exact counting

Starting with the 626 ordinary size shapes, repeatedly merge two current parts and record distinct sorted outcomes. These are exactly the shape coarsenings: any partition of the fine pieces into coarse groups can be realized by pairwise merges within its groups, and every such merge is a coarsening. The exact closure contains 2,530 shapes.

Use the pinned earlier joint census and directional certificate to calculate the already certified label counts of each size shape. Since each new test covers all labels of an eligible shape, subtract that shape's exact existing positive count and retain only the difference. Among previously not fully covered profiles, the direct test adds 19,991,259 profiles on 1,412 shapes; the singleton test on shapes not counted by the direct test adds 9,710,289 on 533 shapes. This is exactly 29,701,548 new relative to the pinned 77,384,871 baseline; overlap with any running double-merger searches has not been included in these numbers.

Standard-library replay reconstructs the pinned shape roster from both parent research packets, then computes the graph closure and exact disjoint totals. CLOSURE.tsv lists its full 2,530-shape output and REMAINING.tsv the exact remaining counts by shape (not labels). The arithmetic proof applies to all three-color balanced phases, not just the dimension-34 count.
