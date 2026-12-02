# Four internal vertices: an all-orders Sumner subclass

**Theorem.** For every n and every oriented n-vertex tree whose underlying tree has exactly four vertices of degree at least two, every tournament on 2n−2 vertices contains it. This is a finite symbolic-window computation with an analytic residual argument, not a Lean proof. It is an all-orders result: the finite states below represent arbitrary bundle sizes, not an upper bound on n.

The four internal vertices induce a tree: a path on four vertices or a star on four vertices. Every other vertex is an original leaf joined to an internal vertex. Each core vertex has a bundle of incoming and a bundle of outgoing leaves. A core endpoint requires at least one leaf, so positive support contains both path endpoints or all three star peripheral vertices. The total number of placements demanded outside the four internal vertices is I+O=n−4. An isolated lack of success of a window template is not a tournament obstruction.

[Reid and Wormald](https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/) already prove all orientations of caterpillars of diameter at most four and caterpillars with directed spine at host 2n−2; see explicit attribution on p.2 of the [Havet–Thomassé paper](https://www.math.ru.nl/OpenGraphProblems/TimV/%5BHavet%20and%20Thomass%C3%A9%5D%20Median%20Orders%20of%20Tournaments.pdf). Thus the monotone path spine is credited to them rather than claimed here. The four-vertex star heart is not a caterpillar's core: each of its three peripheral internal vertices has a leaf, so all three appear after removing original leaves. The class overlaps existing arborescence/bi-arborescence results; a nonmonotone spine does not by itself imply novelty. For an example outside that overlap, the residual star below is not a bi-arborescence under [Dross–Havet, Corollary 14’s definition](https://arxiv.org/pdf/1812.05167): its two peripheral sources b,d each feed a pendant sink, so any common in/out root comparable by directed paths to one such sink would have to be in {b, that sink}, and to the other would have to be in a disjoint pair. A nonmonotone path example outside the same overlap has spine 0→1←2→3 and an extra successor leaf at each of 0,2,3; the pendant sinks immediately reached from the two distinct sources 0,2 give the same obstruction to a common root. There is no publication-priority or full Sumner claim.

## Exact symbolic window lemma

Fix a maximum-forward vertex order in the host. Every contiguous interval restricts to a maximum-forward order on its own tournament, since permuting an interval does not alter the count of arcs between it and the exterior. Moving the last (respectively first) vertex of an interval to the opposite end shows that this vertex receives from (respectively sends to) at least half the other vertices in the interval, rounded up.

Use a contiguous window of h∈{4,5,6} seats. Put L=2I+d seats before and R=2O+(6−h−d) after the window, for a predetermined integer d satisfying −1≤d≤7−h. Their total plus the window is exactly 2n−2. Around each injected heart anchor at position i (0-based), define left credit δ^−=2 times its in-neighbor count on earlier window seats minus i; similarly δ^+=2 times its out-neighbor count on later window seats minus h−1−i. These credits are in [0,h−1] by feedback. For either side of width W the known lower bound on the *exterior* compatible pool at a given anchor is exactly the integer expression floor((W+1−δ)/2), justified by applying feedback to the longer interval and subtracting the already known compatible window neighbors. Do not subtract window occupants twice: this calculation already excludes every window vertex, even unused positions.

Optionally some original leaves are injected into unused window positions using their checked orientation from the anchor. Let the side in consideration have a total B in the full tree; let p_j of them be seated in the window at anchor j, t=sum p_j, and m_j=a_j−p_j be the still unembedded multiplicities. Order all positive exterior jobs by descending credit δ, so their guaranteed pools are nondecreasing. Greedy succeeds if the cumulative demands through each job are at most its guaranteed pool; at most the number of previously used seats can be unavailable in that pool. In terms of normalized side excess e=W−2B, the exact tested sufficient inequalities are

    e ≥ −2B,
    e ≥ δ_j − 1 − 2t − 2 Σ_{k later than j} m_k    for each positive exterior job j.

Signs use disjoint exterior intervals; left and right tests are independent. Job ties can be broken arbitrarily; the last tied job gives the strongest inequality.

For each of the eight original counts replace any a_j≥3 by 3. This suffices rigorously: there are at most h−4≤2 window leaves, so a saturated bundle retains a positive exterior job. Its possible window selections and the exterior job order are unchanged when the actual bundle rises. Every right hand side above is nonincreasing under such increases. Hence any certified saturated pattern proves its entire unbounded family; no exact equivalence for more flexible splits is required. The extra in-window placements are used only for star cores.

For a saturated pattern one must choose a *single fixed* pair (h,d) before seeing the host's local word. At that pair each maximum-forward local word may have its own successful injection and leaf placements. The program first intersects feasible patterns over all words at the chosen pair; only then takes the union over all allowed pairs. It considers every injection of the 4-core into the h-window, and in the star case each remaining window seat is assigned to no leaf or to one of four parents with sign forced by the observed arc. No width above six occurs. The model counts for h=4,5,6 are 4,17,108; model generation checks that no vertex permutation increases the count of forward arcs. See the independent subset-DP model check.

Results by core sign word, defined by ordering the edges (0,1),(1,2),(2,3) for the path or (0,1),(0,2),(0,3) for the star; 1 means displayed direction:

| Core | words | verified saturated pairs per word | admissible per word |
|---|---|---:|---:|
| Path | 1–6 | 57,600 | 57,600 |
| Path | 0,7 | 57,537 | 57,600 |
| Star | 0,7 | 54,000 | 54,000 |
| Star | 1–6 | 53,991 | 54,000 |

For path words 0 and 7 use Reid–Wormald regardless of the window table. For star, the remaining 54 saturated pairs are exactly the following one shape, up to reversal and peripheral permutation: c→a, b→c, d→c, with only x≥3 incoming leaves at a and y,z≥1 outgoing leaves at b,d, respectively, and no leaves at c. The exact bit-word ledger records these rows. The following independent argument in fact allows x≥1.

## Analytic finish for the remaining mixed star

Relabel b,d so y≥z. Let t=y+z and n=x+t+4. If the tournament has a vertex of outdegree at least

    B=max(2(x+z)+4, n−1),

place b there. In its out-neighborhood, embed the remaining caterpillar on x+z+3 vertices (delete b and its y leaves) by Reid–Wormald: its heart is a three-vertex path and its diameter at most four. Its c image is certainly an out-neighbor of b. The inequality B≥n−1 leaves at least y distinct successors for b's leaves.

Otherwise the maximum outdegree is at most B−1. Since it is at least n−1 by averaging, B is strictly greater than n−1, so the maximum is at most 2(x+z)+3. Let H consist of outdegree at least t+3. The other vertices have outdegree at most t+2; the host's mean outdegree is x+t+5/2. If the upper bound 2(x+z)+3 were at most t+2, this would contradict the mean. Otherwise the degree sum gives

    |H| ≥ M (x+1/2) / (2x+z−y+1) ≥ M/2 = n−1,   M=2n−2,

because y≥z. Choose a of indegree at least n−1 and put S=N⁻(a). If some c∈S\H had at most one predecessor in H, it would dominate at least |H|−1≥n−2=x+t+2≥t+3 vertices, contradiction. Thus if S\H is nonempty, choose such a c and assign two distinct H predecessors to b,d. Neither predecessor can be the already appointed a, since c→a. If S⊂H, any four distinct S vertices contain a transitive triple (take any vertex and two of its neighbors of one sign); assign its sink to c and the others to b,d.

The three core arcs hold. Each of b,d has at least t exterior successors, so one can select their y+z leaves greedily even if the pools overlap. Initially a has at least n−1−3=x+t exterior predecessors. After the t leaves already placed, at least x remain. This completes the remaining star cases and the theorem.

The embedding statement itself makes no assertion about an optimal smaller target for this subclass, a novelty priority, or solver/kernel formalization.


## Comparison to general results

[Kühn–Mycroft–Osthus](https://arxiv.org/abs/1010.4430) proves Sumner for sufficiently large orders, but not this all-orders subclass by itself. [Benford–Montgomery, Theorem 1.1](https://arxiv.org/pdf/2207.06384) gives host (1+α)n+k for fixed α>0 and sufficiently large n (k=n−4 here), rather than this uniform 2n−2. [Ai–Lian](https://arxiv.org/abs/2608.11667) reports an explicit 4n−2k−4 bound for non-bi-arborescences, hence 2n+4 here. Searches for the exact all-orders statement with four non-leaf vertices or for all orientations of diameter-five caterpillars did not locate a direct theorem. That search result does not establish priority, especially without a directly accessible copy of the Reid–Wormald original paper (the exact used scope is corroborated in subsequent sources).
