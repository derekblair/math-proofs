# Sharp designated-balance thresholds with zero, one, or two overlap conflicts

These are local thresholds for finding a pair inside a prescribed antichain, not a resolution of the global 1/3–2/3 conjecture.

Let T be a designated antichain. Every distinguishing outsider omits at most two labels of T; i.e., it is incomparable with at most two members of T. Consider the distinct nonempty omission types separately on each side. Flag a pair {i,j} if it occurs as a size-two omission type and intersects another distinct nonempty type on that side. Take the union of flags from the two sides. If this graph has a vertex cover of size at most k and |T|≥k+4, a pair in T has both linear-extension orientations strictly greater than 1/3. Indeed, remove a vertex cover and choose four among the rest; the restricted omission types are disjoint on both sides as shown in [the sharp four-label theorem](balance-four-disjoint-full.md). The margin there applies with the same ambient poset. This remains true if instead there are at most k unordered intersecting pairs of distinct types in total, counting the two sides separately: choose the shared label for each such conflict, which covers every flag. (Distinct types of size at most two have at most one common label.) The upper bound holds for every k, but is only proved sharp here for k=0,1,2.

| Allowed conflict budget k | Exact sufficient size | Failure one label below |
| --- | --- | --- |
| 0 | 4 | 3 designated labels in a 7-element poset |
| 1 | 5 | 4 designated labels in an 11-element poset |
| 2 | 6 | 5 designated labels in a 15-element poset |

The same rows are sharp for either definition of budget: minimum vertex-cover size in the flagged graph, or number of intersecting pairs of distinct types. The 11- and 15-element examples even have their conflicts involving one nested singleton/pair on each active side.

## Actual obstruction with one overlap

Label T by 0,1,2,3. Use a lower chain 4<5<6<7<8 and upper chain 9<10, all lower vertices below all upper vertices, no neutrals. The first three lower vertices omit {0}, the remaining two omit {0,1}, and both upper vertices omit {3}. Apart from these omissions, every lower (respectively upper) vertex is below (above) the indicated T labels. There are no other comparabilities except the transitive consequences. The only overlap is {0} with {0,1}, and the flag graph is just 01. The 154 full extensions have forward counts [104,126,136,111,127,109] in lexicographic pair order. Every count exceeds 2·154/3. The best designated pair's worse probability is 25/77<1/3.

## Actual obstruction with two overlaps

Label T by 0,1,2,3,4. Use a lower chain 5<6<7<8<9 and upper chain 10<11<12<13<14, all lower vertices below all upper ones, no neutrals. The first three lower vertices omit {0}, the remaining two omit {0,1}; the first two upper vertices omit {3,4}, the remaining three omit {4}. Other cross-T comparisons and transitive closure are as above. There is one overlap on each side. The disjoint flagged edges 01 and 34 give minimum vertex cover exactly two. The 1,374 full extensions have forward counts [918,1104,1200,1254,969,1119,1200,969,1104,918] in lexicographic pair order. Every count exceeds 2·1,374/3. The best designated pair's worse probability is 76/229<1/3.

## Verification and open edge

The [Lean file](balance-overlap-witnesses.lean) checks that these two finite strict relations are irreflexive and transitive, T is an antichain, the explicit omission sets are correct, and all claimed counts and strict failures hold. It proves the generic enumeration both complete and duplicate-free against the formal specification of permutations respecting all strict precedences; the enumeration and numeric count checks require no axioms, and generic soundness uses only standard axioms. [Independent Python replay](balance-overlap-witnesses.py) uses labelled ideal dynamic programming, transitive closure and vertex-cover enumeration. The no-overlap witness is separately [verified in Lean](balance-three-disjoint-counterexample.lean). The upper bound and its analytic reduction are written proofs, with the finite certificate checked in Lean. Direct Google access was unavailable; no priority claim. For k=3 the threshold is between six and seven; the general two-sided cap-two threshold remains between six and ten.

## Sharpness persists with size-two types only

For one conflict, the 14-element witness with lower incomparable chains of lengths 2 and 6 omitting {0,2} and {0,1}, respectively, and an upper chain of length 2 omitting {3}, shows that nesting a singleton type inside a pair is already unnecessary. There are 6,192 extensions, with forward counts [4584,5292,5664,4200,5088,4512].

In fact the one- and two-conflict obstructions remain even if every distinguishing outsider omits exactly two designated labels:

- **One conflict, n=17:** T=0,1,2,3. Lower incomparable chains of lengths 3 and 8 omit {0,2} and {0,1}, respectively. One upper chain of length 2 omits {0,3}. All D<U. Exactly one overlap on the lower side; flags 01 and 02 share endpoint 0. There are 54,230 extensions, and lexicographic forward counts [36707,40986,45430,36465,44880,40205].
- **Two conflicts, n=21:** T=0,1,2,3,4. Lower incomparable chains of lengths 2 and 6 omit {0,2} and {0,1}; upper incomparable chains of lengths 2 and 6 omit {2,4} and {3,4}. All D<U. Exactly one overlap on each side. Flags 01,02,24,34 form the path 1−0−2−4−3, with minimum cover two. There are 2,159,808 extensions, and counts [1588944,1844304,1958880,2057664,1484448,1751232,1958880,1484448,1844304,1588944].

All unspecified comparisons use the exact omissions as above; there are no neutral outsiders or extra within-side edges beyond each chain. All forward probabilities strictly exceed 2/3, so these are actual failures, not conditional-mixture reconstructions. [Python ideal DP](balance-uniform-pair-types-witnesses.py) checks raw-mask closure, strict direction, omissions, overlaps, exact cover and counts. [Lean kernel checks](balance-uniform-pair-types-witnesses.lean) verify the finite transitive closure, exact omission types, frontier DP values and imbalance with only propext. The frontier recurrence counts one next vertex per step and sums over equal ideals; this generic interpretation is a written argument here.
