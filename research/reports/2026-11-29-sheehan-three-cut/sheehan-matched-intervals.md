# Matched red intervals and a sharp multi-interval parity barrier

Let a graph have a reference red Hamilton cycle \(R\), and call its other edges green. A red interval is a nonempty sequence of consecutive vertices in that cyclic order, equipped with the corresponding red path (possibly cutting one closing edge if it is the entire cycle).

**One-interval theorem.** If an even red interval \(I\) has a perfect matching in its induced green graph, then there is a different Hamilton cycle retaining every red edge outside the path on \(I\). More generally it suffices that each connected component of the green graph induced on \(I\) has even order.

Proof: an even connected graph in the sense of having an even number of vertices has a spanning odd-degree subgraph. For example, join each pair of an arbitrary pairing of its vertices by a path and take the symmetric difference of their edges; each vertex is odd exactly because it is paired once. Do this separately on each green-induced component. On \(I\), retain the reference red path and add the selected green odd-degree subgraph. Every internal vertex of the path has odd degree. Thomason's **1978 Corollary 1.2** directly gives an even number of Hamilton paths between its specified endpoints; the red path is one, so splice another into \(R\). This corollary is stated for multigraphs, with paths counted by labeled edge sequences in §1. Equivalently add a newly labeled artificial closure edge \(f\), obtaining all odd degrees, and invoke parity through \(f\); a parallel edge with a different label is harmless. The endpoint version does not require this completion. In the simple quartic edge partition \(R+B\), where \(B\) is a green 2-factor, each induced green component of even order is an even path or an even cycle and has a perfect matching. The even-component requirement is necessary for the specific method of demanding all odd degrees in this one-edge completion, by the handshaking lemma on each green component. This is not a necessary condition for a second Hamilton cycle.

In particular, an eligible interval internal to one shore preserves all eight reference crossings. More generally \(k\) pairwise vertex-disjoint eligible intervals yield at least \(2^k\) distinct Hamilton cycles preserving every red edge outside those intervals, because local alternatives can be chosen independently. In a green 2-factor, suitable intervals can be detected in quadratic time up to disjoint-set factors: for each red start, extend the endpoint maintaining the connected components and count of odd components of the induced green graph, updating at most two incident green edges per inserted vertex.

## An unbounded eight-crossing family without short internal two-switches

Take one shore with odd cardinality \(2m+3\), \(m\ge7\) odd. Its four red path components are one long path with vertex order
\[
 a_0,a_1,\ldots,a_{m-1}, b_0,b_1,\ldots,b_{m-1}
\]
and three singleton vertices \(u,v,w\). Its blue cycle is obtained from the sequence of ordered pairs
\[
 (a_i,b_{2i\bmod m}),\quad i=0,1,\ldots,m-1,
\]
by inserting the three singleton vertices at any three distinct pair boundaries in the cyclic sequence. Every pair supplies a green matching of the long path (the map \(i\mapsto2i\bmod m\) is a permutation). Blue and red do not intersect: the only red edge between the two groups is \(a_{m-1}b_0\), and even before inserting singletons the only possible blue neighbors of \(a_{m-1}\) among the \(b\)'s are \(b_{m-2}\) and \(b_{m-4}\). Thus the theorem applies to the whole long path.

There is nevertheless no Hamiltonian two-edge switch preserving the eight crossing edges on this shore. A two-switch uses two internal red edges whose initial endpoints on oriented \(R\) are joined by one green chord and whose terminal endpoints are joined by the other green chord; the opposite pairing separates rather than reconnects. Reversing the entire red long path changes neither eligibility nor this condition. When both red edges are in one group there are no blue chords joining their endpoints. When each is internal to a different group, the possible \(b\)-neighbor indices of \(a_i\) lie in \(\{2i,2i-2\}\bmod m\); those of \(a_{i+1}\) lie in \(\{2i+2,2i\}\bmod m\). Their differences are \(0,2,4\), never the requisite \(1\bmod m\). The single red bridge between the groups cannot participate, since connecting its endpoints to a monochromatic red edge with two cross-group green chords is impossible. Only the long red path has internal edges, so in particular the old between-path rectangle condition never applies.

Glue any two such shores by visiting their four red components alternately in one red cycle, using one crossing edge per adjacent pair in that cyclic list. Their components are nonempty and distinct, so no parallel crossing edge is made even for singleton components. This gives simple quartic graphs with exactly two blue cycles, odd and arbitrarily long, with eight red crossings. A two-edge switch preserving all eight crossings cannot use internal red edges from both shores, since green never crosses, and cannot occur on either shore by the preceding argument. A longer alternate Hamilton preserving the eight crossings nevertheless exists by the matched-interval theorem.

## Why the matching-completion argument does not extend directly to two intervals

In a cubic completion one cannot simply replace the one protected artificial edge by two while keeping the Smith/Thomason conclusion. In the triangular prism, choose two distinct rungs \(f,g\). There is exactly one Hamilton cycle through both: any Hamilton cycle crosses between the two triangles a positive even number of times, so it uses precisely those two rungs. On each triangle the required spanning path between their rung endpoints is unique. Here \(f,g\) are disjoint. Deleting them from the reference Hamilton cycle leaves two red paths; the prism complement of the reference is a spanning green matching on their union. Thus a matching on the union of multiple intervals cannot alone force an alternate **preserving both outside connections**, even though it makes the abstract completion cubic. This is a barrier to the proposed proof method, not to Sheehan's conjecture or to switches using different crossings.

Thomason's parity input: [Hamiltonian cycles and uniquely edge colourable graphs](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). Related protected-edge routes use different criteria, e.g. Goedgebeur–Jooken–Lo–Seamone–Zamfirescu, [Few hamiltonian cycles](https://arxiv.org/abs/2211.08105), §4.1, based on independent domination. No priority claim; general degree four and stronger crossing-signature restrictions are not settled here.

## Unconditional existence for a complementary factor of two cycles

In a quartic graph the complement of the red Hamilton cycle is a green 2-factor.
- If every green cycle is even, a green perfect matching on the full graph and Smith–Thomason suffice.
- If precisely one green cycle is odd, omit any one vertex \(x\) on it. The remaining vertices form a consecutive red interval, and their green graph has a perfect matching: the punctured odd green cycle is an even path and all other green cycles are even. This retains both red edges at \(x\).
- If precisely two green cycles are odd and a red edge \(xy\) joins them, omit \(x,y\). Their complement is one red interval and both punctured odd green cycles are even paths. The alternate therefore retains \(xy\) and its two red neighbors.

In particular, if the green factor has exactly two cycles, there is always a second Hamilton, regardless of the cut size: if both are odd, the red Hamilton must cross between them. This consequence is a short application of classical endpoint parity; no priority claim. It does not guarantee a second cycle that uses all eight original crossings, or one using only 2, 4, or 8 rather than possibly 6. When both green cycles are odd, any two red cut edges consecutive on \(R\) do survive the last construction by using either as \(xy\).

A second all-eight Hamilton cannot be required: take green 5-cycles ordered \(0,1,2,3,4\) and \(5,6,7,8,9\), and red order \(0,2,5,7,1,6,3,8,4,9\). The only internal red edges are \(02\) and \(57\). An all-eight Hamilton uses both red crossing incidences at the three singleton vertices of each shore. The two remaining vertices per shore must therefore use the unique edge joining them, \(02\) or \(57\). Thus the red cycle is the unique all-eight cycle, whereas alternatives at fewer crossings exist.

## An infinite obstruction to every matched red interval despite exponentially many cycles

Use \(m\ge2\) disjoint 12-vertex red blocks, concatenate their position orders cyclically, and within each block make a green triangle from the occurrences of each of the four letters of the word
    0,1,0,2,3,1,3,0,3,2,1,2.
Different blocks have disjoint triangle labels. The word has no equal consecutive letters, so red and green edges are disjoint and the graph is simple quartic.

The 13 prefix XOR masks of this word, including the empty prefix, are
    0,1,3,2,6,14,12,4,5,13,9,11,15,
pairwise distinct. Consequently every nonempty within-block contiguous portion has odd multiplicity of some letter. A cyclic red interval either contains a complete block (which already gives odd multiplicities), or its nonempty intersections with visited blocks consist of single contiguous portions. The only way for the intersection with one block to have two nonempty parts is to traverse all other blocks, and then a complete block is already included. Since triangle labels do not repeat across blocks, no cancellation is possible, so no nonempty red interval has a green perfect matching, including the whole vertex set. The corresponding all-odd completion method also never applies.

Nevertheless each block independently admits the alternate spanning path
    0,7,8,6,5,4,3,2,1,10,9,11
with the same endpoints as the reference block path (numbers here denote *positions*, not triangle letters). Every nonred step uses a monochromatic triangle edge. Choosing these paths independently yields at least \(2^m\) distinct Hamilton cycles with the same between-block red edges. There are \(4m\) odd green cycles, so this does not contradict the two-cycle result.

## Four-edge-connected strengthening of the obstruction

Take \(m\ge2\) blocks with disjoint four-letter palettes, using within each block
    0,1,0,2,1,3,2,0,2,3,1,3.
In the linear concatenation, swap the colors of the last position of each block \(i<m-1\) and the first position of block \(i+1\). Do **not** swap at the cyclic wrap. For each color put a green triangle on its three occurrences after the swaps. Index red vertices by the unchanged position order. Each swap replaces the three affected consecutive comparisons by comparisons between distinct palettes; the wrap and the other red edges are also green-disjoint. The graph is simple quartic.

The old within-block prefix list is
    0,1,3,2,6,4,12,8,9,13,5,7,15.
All prefix states in the unswapped linear concatenation are distinct; each has at most one *partial* palette, where the four-bit field is neither zero nor full. Two such states cannot be global complements except at the two full-word endpoints: if both states have a partial palette, complementation preserves its position, but in any other palette both states have the same full/empty value; if both are boundary states, their full palettes form initial segments, and the complement of an initial segment is an initial segment only at the endpoints. A swap modifies exactly one state, at its boundary, with two partial palettes precisely the adjacent pair there (one deficient in last color 3, one containing only first color 0). These states cannot equal/complement an unmodified state or a different modified state. Therefore all prefix masks of the actual word are distinct and noncomplementary except the empty/full endpoints. Every color appears three times, so a nonwrapping proper interval of even multiplicities would give equal prefix masks, and a wrapping one would give complementary masks. Neither is possible; the full interval also has odd multiplicities. Thus there is no matched red interval.

For connectivity, build a graph on the individual triangle colors, joining two if their occurrences interlace in the red cycle (a cyclic subsequence A,B,A,B). Inside each palette, color 0 interlaces with 1, 2 and 3, witnessed by original positions \((0,1,2,4)\), \((0,3,7,8)\), \((0,5,7,9)\). The swaps preserve relative order of positions belonging to a single palette, so these edges survive. A swapped adjacent boundary adds an interlacement between color 3 of the earlier palette and color 0 of the later: choose an earlier occurrence of 3, the moved first 0, the moved last 3, and a later occurrence of 0. Hence the interlacement graph is connected across all palettes. A nonempty proper green-closed red interval would separate two color classes joined by an interlacement edge, which is impossible for an interval and its complementary interval. Every nontrivial cut of the quartic graph has even size and contains at least two red edges. If it had size two, its side would be a red interval with no green crossing, just ruled out. The graph is therefore 4-edge-connected.

Each block has the alternate terminal path
    0,1,2,3,6,7,8,9,5,4,10,11,
whose only green chords join interior positions, and whose first and last edges are red. Moving colors of the endpoints therefore does not affect any of these local alternate paths. Choosing independently gives at least \(2^m\) distinct Hamilton cycles retaining all inter-block red edges. The finite Lean companion checks this gadget's masks, triangle counts, interlacing witnesses, and alternate path, not the unbounded composition argument.

A sharper all-triangle statement and a proof of the exact five-color threshold are in [the triangle-threshold note](sharp-triangular-interval-threshold.md).
