# An identity strip for one neighboring pair of holes

For any jump k ≥ 2 and width parameter w=k+1, if the cyclic pending mask has **exactly one edge whose two slots are inactive**, there is an endpoint-free strip that preserves its entire labeled matching. (The zero-pair-free case is [separate](NO-NEIGHBORING-HOLES.md).) This proves a local construction, not the general Pensaert conjecture.

Use the rotating coordinates of the previous note. At time i the active pair consists of cyclic slots i and i+1. For a mixed pair nothing changes in this reference frame; two active slots normally transpose their path labels. A cup at two holes activates both slots and marks the resulting two ends of the same component. A cap at two active slots deactivates them and joins their components. If one endpoint of a cup and one old path label reach a cap, the other endpoint of the cup now carries that old path label. This absorbs the cup without closing a cycle or joining two old labels. Thus it suffices to construct a strip in which every cup is absorbed this way. Always finish at a multiple of w after the last cap, so that reference and physical supports agree.

## Unequal neighboring runs or no other hole

Let the unique double hole be the pair at d,d+1. Its neighboring runs of ones have lengths A on the left and B on the right. Fill the pair with a cup at time d, then use ordinary through moves on the dense mask until a cap back at the same pair at time d+pw. If the two holes were the only holes, this dense mask is full. In the frame immediately after the cup, a full turn has one fixed outer label and a k-cycle of inner labels; the two positions of the cup are one of each after relabeling to the phase of the chosen cut. One turn brings exactly one cup endpoint back to the cap. The cap absorbs the other needed label instead of forming a loop.

When there are other holes, the dense run containing the cup has length A+B+2. Its permutation over one full turn is a cycle. At the cup phase the other transpositions of that turn split into two runs of sizes A+1 and B+1; their disjoint cycles are joined by the pair transposition. Consequently the two cup slots are separated on the resulting cycle by cyclic distances A+1 and B+1. Omitting the last transposition to use a cap does not change how many cup ends reach the unordered pair. For A≠B take p=min(A+1,B+1): precisely one of the two cup ends returns to the pair, and the cap absorbs the cup. No other cups or caps are used. If A=B the pair is antipodal, so this same-pair one-cup method does not work.

## Equal runs of length at least two

Choose the neighboring pair e=d+1 inside the same dense run, retaining at least one active slot between it and either adjacent isolated hole. If we put a double hole at e instead, its two neighboring runs are unequal. Treat the cups/caps as a relocation. Start with a cup at d and close a cap at e after an appropriate number of full turns and the fixed partial turn. The two slots at d are an antipodal pair of the dense-cycle permutation at that phase. The two slots at e are a nonantipodal pair at phase e. Changing the phase conjugates the cycle by the intervening partial-pass permutation, sending antipodal pairs to antipodal pairs, so it suffices to reason in one common phase. The orbit of the antipodal pair comprises every antipodal pair of this cycle, and some such pair intersects the nonantipodal target in exactly one slot. Thus one of the cyclic number of turns absorbs the starting cup and moves the double hole to e. Conversely, rotate the nonantipodal pair until one of its slots matches an endpoint of the antipodal pair; the other slot cannot match. This gives an absorbing cap back at d. The two phases restore the original full mask and every selected path still goes left to right.

## Equal runs of length one

Use six events, at times relative to the first visit to d:

    0      cup at (d,d+1)
    w−1    cap at (d−1,d)
    2w−2   cup at (d−2,d−1)
    3w−2   cap at (d−2,d−1)
    3w−1   cup at (d−1,d)
    3w     cap at (d,d+1)

Initially, slots d−2 and d+3 are isolated holes, slots d−1 and d+2 active. The two isolated holes may be the same slot when w=5. Immediately after the first cup, the swap at (d+1,d+2) moves its right end to d+2; no swap across the inactive d−2 occurs. The first cap at (d−1,d) therefore absorbs the cup, leaving the three holes d−2,d−1,d. Its two active neighbors stay active. The next forced cup, at (d−2,d−1), fills the first two of these three. Before the cap a turn later its end at d−2 swaps into slot d−3, which was active because d−2 was originally isolated, while the end at d−1 has no swap across the still-inactive slot d. Thus that cap again absorbs the cup and restores the three holes. The next cup at (d−1,d) makes d active temporarily, and the immediate cap at (d,d+1) absorbs this cup because d+1 is an old label. This leaves exactly the original mask. Every other scheduled pair is active-active or mixed; there are no additional cups or caps.

## From through matchings to identity

Each construction induces a permutation of the original active labels, since there are no internal cycles, no two left ends paired and no two right ends paired. Repeat the strip by its permutation order to get the identity matching. It can then be inserted at any visit to the same pending mask, preserving the exact exterior problem. This does not require choosing one witness for each exterior.

The independent checker `node one-neighboring-pair.js` constructs literal edge graphs, verifies all interior degrees, checks that every component is a left-to-right path and composes the resulting explicit permutations. It passed 49,371 masks (all eligible k=2 through 17, deterministic samples k=18 through 127). In the fixed jump-nine short catalogue, 6,737 signatures visit a mask with no adjacent hole and 2,177 more visit a mask with exactly one adjacent-hole pair. The remaining 439 signatures cannot be certified by these two lemmas alone; the published jump-nine replay handles them without relying on these lemmas.
