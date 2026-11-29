# Exact directed TSP in singly exponential time in the number of vertices outside a typed core

**Theorem.** In a complete directed graph with signed binary-integer arc weights, suppose a supplied core U has normalized internal costs K[row(u),col(v)] for all distinct u,v in U, for separate supplied row and column type maps using a and b types. Normalization can subtract arbitrary per-label row and column potentials and add a constant back. Arc weights touching the m=n−|U| outside vertices are unrestricted. For every fixed a,b, the exact minimum tour cost can be computed deterministically in **2^O(m) times polynomial input size and polynomial space**. More explicitly, the exact k-color splitter cited below gives
```
(16 (3 e a b)^2)^m 2^o(m) poly(input).
```
For m=O(log n) this is polynomial time. The leading exponential is independent of the size of the core. This is not a bound of this form for arbitrary TSP without a supplied structured core.

## 1. Color just the labels that touch the outside

If m=0 the optimum is the type transport problem in [the main report](block-additive-core-tsp.md). If |U|≤m, an ordinary nonmemoized midpoint recursion for directed TSP uses 4^n·2^O(log²(n+1)) time and polynomial space, and n≤2m. Otherwise, as in the main report, any tour has d≥1 multivertex core runs and s singleton core runs, satisfying d+s≤m and 2d+s≤|U|.

The special core labels are the s singletons and the two boundary labels from each of the d multivertex core runs. There are k=s+2d≤2m. A k-perfect hash family gives a coloring with k colors that is injective on any fixed k-subset. Enumerate a coloring, then designate each color as a singleton, exit, or entrance. There are at most 3^k role choices. Also guess the joint row/column type of the physical label used for each color, at most (ab)^k choices. All selected labels are then distinct automatically. The middle type inventory equals the core inventory minus these k guessed joint types; no joint assignment across different colors is needed.

[Gutin, Reidl, Wahlström and Zehavi, Theorem 4 and §7](https://arxiv.org/abs/1706.03698) provide a splitter with e^(k+o(k)) times a polynomial in the input many members at α=1, enumerable with polynomial delay and space. Only one coloring and one branch are live at a time. The implementation also includes a simpler, self-contained streaming family with 2^O(k) times polynomial input time; its bound has a larger constant than the display. We credit [Naor, Schulman and Srinivasan](https://doi.org/10.1109/SFCS.1995.492475) for the classical splitter framework.

## 2. A color representative is local to a path

After removing the unknown middle labels, use the exit colors as distinct virtual sources and the entrance colors as distinct virtual sinks. The internal labels of these paths are exactly the m known outside vertices and the s singleton colors. A path must begin exit→outside and end outside→entrance. Each singleton color must be immediately preceded and followed by outside labels x,y. Charge:
- exit to x: minimum w(u,x) over physical labels u of that color and joint type;
- y to entrance: minimum w(y,u) over eligible physical labels;
- outside x to outside y: its original directed cost;
- outside x, singleton color, outside y: minimum w(x,u)+w(u,y), with the **same** eligible physical u in both summands.

Missing representatives or forbidden adjacencies are infeasible. Costs touching a singleton are charged only at the triple, not as two independently minimized arcs. The local predictions never conflict because a color is used for exactly one role. For every packed cover the independently minimizing physical representatives and the predetermined leftover inventory are simultaneously realizable.

## 3. Pack paths in source order and price the triple seams

Sort the virtual exit colors. Concatenate their paths in that order, omitting the sources. The word contains all m outside labels, all s singleton tokens and all d entrance tokens, so its length q=m+s+d≤2m. It starts outside and ends at an entrance. Insert the next exit immediately after an entrance; therefore the rank of each entrance determines the source that began this path and the source used for the next reset. The reset cost is the next exit-to-outside cost, not a transition out of the previous entrance. Left subword sink counts fix the right incoming rank. A singleton triple never crosses a path reset: an entrance or an omitted exit is never an outside neighbor of a singleton.

For a fixed subset and incoming sink rank, return minimum internal costs indexed by the first and last two labels (or the entire word if shorter) and the directed type transition table D. Each entrance leaf charges the unit D[colType(exit),rowType(entrance)] at its known rank. On splitting a subword into equal halves, compute each child's finite map once, combine matching boundaries, add the one crossing pair and at most two crossing singleton triples, and min-plus convolve transition tables. Test the first/final labels and charge the initial exit arc outside the recursion. These are exact exhaustive decompositions of the local cost terms. The nonmemoized tree has 4^q·2^O(log²(q+1)) nodes and logarithmic depth, and there are only (q+1)^O(ab) profile choices per boundary. In particular a constant number of live child maps per recursion frame remains polynomial space, even with signed binary weights.

## 4. Glue one actual tour and bound the running time

The same two-port Euler stitching as in the main report applies. An entrance supplies a row/out port at the end of a residual path, an exit supplies its preceding column/in port at the start; the known table D gives the typed bridges connecting them. Each remaining middle label gives a distinct column-to-row token. Find the minimum connected balanced completion by scored row-to-column edges. Any resulting Euler circuit expands to one Hamiltonian tour, using both physical endpoints on every residual path. For every literal optimum there is an injected coloring and role/type branch encoding it, and every finite branch expands to a literal feasible solution. Therefore minimization is exact.

For each (s,d), the dominant bound using the cited k-color family is e^(k+o(k)) (3ab)^k 4^(m+s+d) 2^O(log²(m+1)) poly(input). Maximize with k,q≤2m and sum the O(m²) outer cases. The middle stitching has polynomial overhead at fixed a,b. Large signed weights affect only polynomial bit overhead, not the exponential base.

## 5. The self-contained streamed family in the prototype

For k≤1 use the trivial coloring. Otherwise compress the explicit input labels to M=min(|U|,2k²) positions. If compression is needed, enumerate affine maps over a prime P≥|U| followed by reduction modulo M. A fixed pair's collision probability is at most 2/M (the affine images are uniform distinct ordered residues, and modulo each bucket has size at most ceil(P/M)). The union bound proves one map is injective on any k-subset. P can be chosen at most twice the domain size and found by elementary search, so this phase is polynomial input time and space.

Put L=ceil(log₂ k) and partition the M positions into ceil(k/L) consecutive intervals. Enumerate interval cuts. For a fixed ordered target k-subset, some cuts put at most L targets per interval. Construct a small local family of maps [M]→[L] that hits every L-subset, using the following greedy covering process. Each random map covers an L-subset with probability L!/L^L≥e^(−L). Generate a map by assigning its entries one by one to maximize the number of as-yet-uncovered subsets covered in conditional expectation. For an L-subset with q assigned distinct colors the conditional contribution is (L−q)!/L^(L−q), or zero if a color collision already occurred. All subsets can be streamed and compared with the list of previously chosen maps. Each round removes at least an e^(−L) fraction of the uncovered subsets. Hence there are O(e^L L log(M+1)) maps in the stored local family, which is polynomial in k. Building it takes 2^O(log²(k+1)) time and polynomial space, and also hits smaller subsets by extension.

Stream the Cartesian product of these local maps over intervals, giving disjoint color ranges. Both interval cuts and choices of local maps together have 2^O(k) possibilities because there are O(k/log(k+1)) intervals, M=O(k²) and the local list is polynomial size. There are at most L·ceil(k/L)=O(k) colors. Stream each choice of k role colors, renumber them and mark the others as ordinary middle-only options. This adds 2^O(k) possibilities and preserves injectivity on every special k-subset. This is the implementation's deterministic, polynomial-space guarantee, not a claim to implement the sharper cited family.

## Verification and scope

- `python3 core-perfect-hash.py`: 344 target sets checked, including affine compression.
- `python3 block-additive-color-tsp.py --self-test`: 53 complete signed literal tour optima with the streamed family, 554 individual fixed-color checks including 33 infeasible cases, and 48 full profile tables independently enumerated.
- `ColorCoreSeams.lean`: formally checks the exact pair and triple seam decomposition for arbitrary list lengths. This is not end-to-end formal verification.
- The implementation exposes the typed, strict-majority cost solver; the proof handles the small-core fallback separately. It does not reconstruct tours or find a core. No priority or benchmark claim.
