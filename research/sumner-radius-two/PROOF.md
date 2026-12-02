# Every oriented tree of diameter at most four satisfies Sumner's bound

**Theorem.** For (n >= 2), every orientation of an (n)-vertex tree of underlying diameter at most four embeds in every tournament on (2n-2) vertices. The bound is best possible for this class: a regular tournament of order (2n-3) has no out-star on (n) vertices. This is an analytic proof for arbitrary degree and order, not a finite tree or tournament enumeration.

Choose an underlying center, so every vertex is within distance two. Its neighbors with at least one child will be called **arms**; original leaves can be adjacent to the center or to an arm. The center and its (q) arms are the **core** in this proof, even if the center has degree one (harmless for induction). All other vertices are original leaves. For (q=0), the tree is a signed star: if both signs occur, the sets of vertices with indegree (<I) and outdegree (<O) have sizes at most (2I-1) and (2O-1), respectively, too small to cover the host; and if only one sign occurs, averaging gives the desired semidegree. This includes the single arc.

We repeatedly use two elementary facts. In a tournament the number of vertices with a specified semidegree less than (d), for (d >= 1), is at most (2d-1), by the mean in their induced tournament. In a maximum-forward order, an endpoint of any interval has at least half the interval's other vertices as in-neighbors (right endpoint) or out-neighbors (left endpoint), rounding up. Moving that endpoint to the opposite end proves the assertion.

## 1. Same sign on all core arcs

Reverse the orientation if necessary so the center sends to every arm. Let (I,O) be total incoming and outgoing original leaves relative to their parents. In a maximum-forward host order reserve (2I) positions on the left, a middle window of (2q) positions, and (2O) on the right. These are exactly (2n-2) seats.

At window position 0 seat the center. Its first (q) successors within the window are at positions (p_i <= 2i-1), for (1 <= i <= q), by applying feedback to each prefix of length (2i). Place all (s) arms carrying incoming leaf bundles among the first (s) of these images; their assignment within this set is arbitrary.

For incoming arm (i <= s), full-prefix feedback gives at least (I+⌈ p_i/2⌉) predecessors. Discard all (p_i) earlier middle positions. Its left-wing pool is at least (I-⌊ p_i/2⌋ >= I-(i-1)). Schedule incoming arm jobs in decreasing (i): at least (i-1) leaf jobs of positive size still follow the job at (i), so its cumulative demand is at most (I-(i-1)). The center's incoming job can come last, since its left pool is at least (I).

For outgoing leaves at any arm (i) (not just an incoming-supported arm), allow **all later positions in the middle and right wing** except occupied core positions. Feedback gives at least (O+⌈(2q-1-p_i)/2⌉ >= O+q-i) outgoing neighbors in this interval. Only the (q-i) later arms are occupied by the core, so at least (O) sign-compatible seats are available, including unused middle seats. The center also has (O+q) later outgoing neighbors, of which at most (q) are used for arms. All outgoing leaves fit greedily, regardless of possible overlap of these pools or their order. These seats are disjoint from the incoming left wing. This proves the pure-center case, with arbitrary original signs.

## 2. Mixed core with at least one aligned leaf

Let (a>0) core arms enter the center and (b>0) leave it, (q=a+b). A leaf is **aligned** if it enters an entering arm, leaves a leaving arm, or is attached directly to the center (either sign). All other leaf signs are called crossings. If an aligned incoming leaf exists, again reserve wings of lengths (2I,2O) and middle length (2q). Place the center at middle index (p=2a-1) (zero-indexed). Seat the (a) entering arms at the latest (a) predecessors to its left, in order (ℓ_1<...<ℓ_a), and the (b) leaving arms at its first (b) successors to the right, in order (r_1<...<r_b). Feedback in intervals ending/starting at the center gives
```text
 ℓ_i >= 2i-2,    r_j <= 2a+2j-2.
```
Assign the entering arms carrying outgoing leaves to the rightmost corresponding (ℓ_i), and the leaving arms carrying incoming leaves to the leftmost corresponding (r_j). Assignments within the two sets are independent.

Use disjoint pools: the left wing and unoccupied left-middle positions for incoming leaves, the right wing and unoccupied right-middle positions for outgoing. For aligned arm leaves, use same-side earlier or later intervals respectively. The entering arm (ℓ_i) has at least (I+⌈ℓ_i/2⌉) earlier predecessors, with at most (i-1) earlier occupied arms, so its available pool is at least (I). The leaving arm (r_j) has at least (O+⌈(2q-1-r_j)/2⌉) later successors, with at most (b-j) later occupied arms, so its available pool is at least (O). At the center the corresponding lower bounds after subtracting (a) or (b) occupied arms are also (I,O).

For the outgoing crossing job at (ℓ_i), start with full-suffix feedback and subtract the (p-ℓ_i) positions through the center and the (b) occupied right arms. The available pool is at least
```text
 O+⌈(2q-1-ℓ_i)/2⌉-(p-ℓ_i)-b
 =O-a+1+⌊ℓ_i/2⌋ >= O-a+i.
```
For incoming crossing at (r_j), subtract from full-prefix feedback the (r_j-p) positions starting at the center and all (a) occupied left arms. The available pool is at least
```text
 I+⌈ r_j/2⌉-(r_j-p)-a
 =I+a-1-⌊ r_j/2⌋ >= I-j.
```
Schedule outgoing crossings in increasing (i); there are (a-i) positive crossing jobs still to follow, so cumulative demand is at most (O-a+i). Schedule incoming crossings in decreasing (j); there are (j-1) positive crossing jobs still to follow and at least one aligned incoming leaf, so cumulative demand is at most (I-j). Then schedule aligned jobs in their respective pools, each of which has the corresponding full side bound. An aligned outgoing leaf alone suffices by reversing all arcs (and taking the reversed host). Therefore the only remaining family has no leaves directly at the center, every entering arm is a source with positive outgoing leaf count, and every leaving arm is a sink with positive incoming leaf count.

## 3. Fully crossed, bare center

Induct on the number (q) of arms. The smaller proper trees needed below are still of radius at most two about the same underlying center and have fewer arms. The two preceding sections and the signed star case handle all noncrossed instances and the induction bases.

Let the (a) source arms have decreasing positive leaf counts (y_1,...,y_a) with sum (Y), and the (b) sink arms have decreasing positive counts (x_1,...,x_b) with sum (X). Then (n=X+Y+q+1), host order (M=2n-2=2(X+Y+q)), and total semidegree (D=M-1). Suppose for contradiction the host avoids the tree.

**Peripheral pivots.** If some vertex has outdegree at least
```text
 max{2(n-y_1-1)-2, n-1},
```
use it as the largest source: deleting that arm and its (y_1) leaves gives a proper tree covered by induction, which embeds in the out-neighborhood. The bound (n-1) reserves (y_1) further successors for its leaves. By averaging, maximum outdegree is at least (n-1), so in an avoiding host it must be at most (2(n-y_1-1)-3). Therefore every indegree is at least (2y_1+2). Dually every outdegree is at least (2x_1+2).

**Center queues.** A monochromatic star with (s >= 1) leaves embeds in any tournament of order (2s), by averaging. Therefore the source forest packs in a tournament of order
```text
 P_Y=max_{1 <= j <= a}(Σ_{i<j}(y_i+1)+2y_j)=Y+u .
```
Indeed choose stars one by one in decreasing size, consuming just (y_i+1) seats per completed star. Define (P_X=X+v) dually for the sink forest. We have (a <= u <= Y), (b <= v <= X), and (u <= y_1+a-1), (v <= x_1+b-1). The lower bounds follow from the last job (as (2s >= s+1)); the upper bounds use (s+1 <= 2s), or the explicit expression (u=max_j(y_j+j-1-Σ_{i>j}y_i)). A vertex with indegree at least (P_Y) and outdegree at least (P_X) serves as center, since the two forests use disjoint neighborhoods.

**One queue already fits the floor.** If (P_Y <= 2y_1+2), all vertices have enough predecessors. If none has outdegree at least (P_X), every indegree is at least (D-(P_X-1)=M-P_X). Choose a maximum-indegree vertex (A) for the largest sink (x_1); its predecessors form a set (S) with (|S| >= n-1). Choose (c) in (S) with at least (b-1) successors in (S) by averaging ((|S| >= 2b)), and seat the other sinks at such successors. None of these sink images, including (A), occupies the predecessor pool of (c). Pack the whole source forest among its predecessors, including the (Y) source leaves. Now every other sink has at least
```text
 M-P_X-Y-q=2X+Y+q-P_X >= X-x_1
```
unoccupied predecessor seats, since (P_X <= X+x_1+b-1). The vertex (A) has at least (n-1-Y-q=X) such seats. Assign the other incoming leaves first, then those at (A). This contradicts avoidance. If (P_X <= 2x_1+2), reverse the argument. In particular the cases (a=1) or (b=1) are already covered.

We may henceforth assume (P_Y>2y_1+2), (P_X>2x_1+2); each queue has a maximizing index at least two (the first term is exactly (2y_1) or (2x_1)).

**Score partition.** As no center pivot works, each host vertex belongs to one of
```text
 L={d^+ <= X+v-1},    H={d^- <= Y+u-1}.
```
They are disjoint: the sum of the two upper caps is at most (2X+2Y-2<D). Let (ℓ=|L|) and (h=|H|). Induced averaging in the classes gives (ℓ <= 2X+2v-1), (h <= 2Y+2u-1); since (ℓ+h=M), equivalently
```text
 ℓ >= 2X+2q-2u+1,    h >= 2Y+2q-2v+1.
```
Every (H)-vertex has outdegree at least (2X+Y+2q-u); every (L)-vertex has indegree at least (X+2Y+2q-v).

**Moderate partition.** Suppose (u <= X+a) and (v <= Y+b). Then (ℓ >= 2b+1, h >= 2a+1); moreover (H)-outdegrees and (L)-indegrees are at least (n-1). At least one of
```text
 h >= X+v+a-1,    ℓ >= Y+u+b-1
```
holds, because otherwise the sum of the two bounds on (h,ℓ) is at most (X+Y+u+v+q-4 <= M-4). In the first case each vertex in (L) has at least (h-(X+v-1) >= a) predecessors in (H). Choose a center (c in L) with at least (b) successors in (L), by its class size. Seat source arms at those (H)-predecessors and sink arms at those (L)-successors. In the second case reverse the roles: every (H) vertex has at least (b) successors in (L) and some (c in H) has at least (a) predecessors within (H). In either case all source/sink images have at least (n-1) relevant neighbors, so after excluding the (q) other core vertices, every leaf job has at least (X+Y) available seats. Greedy placement finishes.

**Extreme partition.** By reversal assume (u >= X+a+1). Fix a maximizing source index (j >= 2). The queue identity gives (y_j >= X+a-j+2). Hence
```text
 Y >= j(X+a-j+2) >= 2X+2a,
```
where the difference from the last quantity is ((j-2)(X+a-j) >= 0). Thus (h >= 2Y+2q-2X+1 >= X+v+a-1). Choose a maximum-outdegree vertex (s) for the largest source (y_1). It is in (H), since (d^+(s) >= n-1=X+Y+q>2X-1 >= X+v-1). Write (S=N^+(s)), and (H'=H minus {s}).

If (2y_1+2 >= X+q), choose (c in S) with (a-1) predecessors in (H') and (b) successors in (S). To see such a (c) exists, any (L)-vertex has at least (h-(X+v-1) >= a) predecessors in (H), hence at least (a-1) in (H'). In (H') at most (2a-3) vertices fail the predecessor condition. In (S) at most (2b-1) fail the successor condition. Since (s is not in S) and (|S| >= n-1=X+Y+q >= 2q), these cannot exhaust (S). Seat all source arms at (s) and the selected (H')-predecessors of (c); seat all sink arms at its selected successors in (S). These images are disjoint by their incident directions. The global indegree floor (2y_1+2 >= X+q) permits all (X) incoming leaves first, since each sink still has at least (X) exterior predecessors.

If instead (2y_1+2<X+q), then (y_1 >= y_j >= X+a-j+2) yields (2j > X+a-b+6 >= a+6) because (X >= b). Consequently
```text
 Y >= j(X+2)>(a+6)(X+2)/2>3X+a-b-3
```
(the last difference is (aX/2+b+9>0)). Thus
```text
 |H ∩ S| >= h-(n-1) >= Y+q-3X+1>2a-2 .
```
Choose (c) in this intersection with at least (a-1) predecessors in (H'): at most (2a-3) members of (H') fail. Seat the sources at (s) and these predecessors. Because (c in H), its outdegree is at least (2X+Y+2q-u >= 2X >= P_X). Pack the entire sink forest (sink arms and all their original leaves) inside (N^+(c)), disjoint from (c) and all selected source arms in (N^-(c)). Since it is a subgraph embedding, the prescribed center arcs to the embedded roots hold automatically.

In either extreme subcase, the only vertices already used are the (q+1) core vertices and the (X) incoming original leaves. For any source in (H') at most (X+q) of its successors are used (its own image is not its successor). Its remaining pool therefore has at least
```text
 (2X+Y+2q-u)-(X+q)=X+Y+q-u >= Y-y_1
```
seats, since (u <= y_1+a-1). Allocate all other source leaves first. The largest source image (s) has outdegree at least (n-1), hence pool at least (n-1-(X+q)=Y) before assigning source leaves, so its final (y_1) leaves fit. This is the desired contradiction and completes the induction.

## Coverage, baseline, and limits

Every underlying tree with diameter at most four has a vertex within two edges of all others, so the presentation used here exhausts the claimed class. In particular this completely closes the star-shaped core for five internal vertices, independently of any previous finite-order or path/fork result. No tournament model enumeration is used. The optional scalar control is supplementary, not a proof assumption or a Lean certification.

[Reid–Wormald's paper](https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/) previously covered diameter-at-most-four **caterpillars**, and directed spines, as explicitly attributed in the [Havet–Thomassé median-orders paper](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf). The latter also establishes the arborescence case; [Ai–Lian](https://arxiv.org/abs/2608.11667) give the sharp bound for bi-arborescences. Our family overlaps these; its fully crossed branches with multiple source and sink arms are not assumed to fall under them. [Kühn–Mycroft–Osthus](https://arxiv.org/abs/1010.4430) covers sufficiently large orders of all shapes; Ai–Lian also supply a general explicit bound. The priority search did not identify this same all-orders radius-two tournament statement, but no exhaustive priority claim is made. The Erdős–Sós diameter-four result in undirected average-degree host graphs and the Gyárfás–Sumner radius-two result in chromatic classes concern different problems. No claim is made on general Sumner or for diameter exceeding four.

For comparison, a direct approximate variant of Section 2 uses a (2q+1)-seat window with center at index (2a), making both sides of the center even. On a (2n-1)-vertex host, the two crossing pool bounds then become (O-a+i) and (I-j+1), so both descending/ascending rank allocations fit even with no aligned leaf. Section 3 is what removes this extra host seat in the fully crossed case.
