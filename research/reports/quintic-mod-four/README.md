# Mod-four Hamilton-cycle law for two even-signature five-port caps

Let two disjoint simple caps H and H' have five distinct designated ports
of even degree, with all other vertices of odd degree. Glue corresponding
ports with five new edges. Suppose each cap has an even number of spanning
Hamilton paths between every pair of ports (zero two-port signature).

For an omitted port j, let q_j(1),q_j(2),q_j(3) count spanning forests
consisting of two paths with endpoints paired according to each of the
three perfect matchings of the four other ports. The five-cycle tester
from the sibling report makes the three pairwise sums even, so the
three residues modulo 2 coincide. Write their common bit as d_H(j).
Label H' by the seam correspondence.

**Theorem.** The number of undirected Hamilton cycles in the glued graph
is congruent to `2 Σ_j d_H(j)d_H'(j)` modulo 4. In particular odd overlap
forces Hamiltonicity but disproves the stronger proposed divisibility
by 2^2 for a graph with two disjoint zero-signature caps; the exponential
**lower bound** from the sibling report is unaffected.

A spanning cycle must cross the seam an even positive number of times.
For two crossings its two sides are independent Hamilton paths with the
chosen endpoints; both counts are even, so each term is divisible by 4.
For four crossings with omission j, the two matching states must differ:
equal matchings close into two cycles, while any two distinct perfect
matchings on four endpoints alternate in one cycle. Thus the four-crossing
count is the sum of six mismatched products. Write the residues on each
side as d+2u_i and d'+2v_i. The bilinear terms 4u_iv_k vanish modulo 4.
Each linear term occurs twice and also vanishes. The six constant terms
contribute 6dd'≡2dd' (mod 4). Sum over the omitted ports.

## A smallest 5-regular, 5-connected witness

Let H on vertices 0,…,6 contain the complete bipartite graph between
{0,1,2} and {3,4,5,6}, together with (3,6),(4,5),(5,6). The ports are
0,…,4. Attach a second copy by the port permutation (2 3), fixing 0,1,4.
Every vertex of the resulting graph has degree 5. The graph has exactly
4,310 undirected Hamilton cycles: 3,216 use two seam edges and 1,094 use
four. It remains connected after every set of at most four vertex
deletions (all 1,471 sets checked), and removing the five left ports
disconnects the cap interior from the other side.

In lexicographic order of endpoint pairs, the cap's two-port counts are
(16,16,20,20,16,20,20,20,20,12). For the first three omitted ports the
four-port pairing row is (4,8,8); for omissions 3 and 4 it is (5,5,5).
Thus d=(0,0,0,1,1), and the permutation produces one common 1.

This witness is smallest **within the stated gluing construction** for a
simple 5-regular graph. Each cap has at least five vertices and odd order
(the degree sum after cutting the five seam edges is 5|V|−5). If a cap
has only five vertices it is K5 because its five port degrees inside are
4. In K5 every four-port matching has two forests, according to which of
the two paths contains the fifth vertex. Its d is zero. A total below
14 therefore cannot have an odd overlap.

The general mismatched-product arithmetic is proved in Lean without
native evaluation. The literal fixture's exact traversal and deletion
certificate are checked separately via Lean native evaluation and a
Python enumerator; the graph-theoretic identification and cap-level
statement are written proofs. The independent interactive Neon xhigh
review suggested investigating pairwise gluing modulo four. Direct live
Google results were unavailable; primary-source indexed searches did
not establish novelty. The general bounded-count quintic question is
not resolved.
