# Twenty-three strong edges where the conjecture allows twenty-one

*Research note for review · 14 December 2026*

Take $K_{6,3}$, join two vertices on the six-vertex side, and give each
of these two vertices two private leaves. This 13-vertex graph has maximum
degree six, contains no eight-cycle, and all **23 edges** form a strong
clique. This rules out the first degree allowed by the survey version of a
conjecture of Cames van Batenburg, Kang and Pirot. For eight-cycles the proposed formula
is exact at every subsequent degree.

## The boundary in the survey

In a finite simple graph $G$, two edges are close if they meet or an edge
of $G$ joins their endpoints. A strong clique is a pairwise close set of
edges. The largest size $\omega'_2(G)$ is the clique number of the square
of the line graph. Write $M_k(d)$ for the largest such size when
$\Delta(G)\le d$ and $G$ has no simple cycle of length $2k$. Chords are
allowed and the joining edges need not belong to the selected set.

[Conjecture 7](https://arxiv.org/pdf/1903.06087#page=3) proposes the upper
bound $B_k(\Delta)=(2k-1)(\Delta-k+1)$. In
[Cranston's survey, Conjecture 29, p. 20](https://arxiv.org/pdf/2210.05915v4#page=20),
the range starts at $\max\{4,2k-2\}$. Thus $k=4$, $\Delta=6$ is included
and the predicted bound is $7(6-3)=21$. Here is the full check.

* The three vertices on the small side have degree six. The two hubs have
  three cross edges, one edge to each other and two pendant edges apiece.
  The remaining four original vertices have degree three.
* The 18 cross edges are pairwise close by completeness. Each hub is
  adjacent to the small-side endpoint of every cross edge, which takes
  care of the pendant edges against the cross edges.
  Pendants at different hubs are joined by the new edge, which in turn
  meets each pendant and is close to every cross edge. This counts
  $18+4+1=23$ strong edges.
* No leaf lies on a cycle. A cycle using the new edge crosses between
  the sides an even number of times and hence has odd length. An even
  cycle alternates and uses at most three vertices per side.

## The complete eight-cycle profile

**Theorem.** For integer caps the exact maxima are

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | $d\ge7$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $M_4(d)$ | 0 | 1 | 5 | 10 | 14 | 19 | **23** | $7d-21$ |

![The maximum at degree six is 23, two above the line. The exact values agree with the line from seven onward.](c8-profile.svg)

*The dashed line is extrapolated below six for comparison. Only integer
caps from six on are at issue in Conjecture 29.*

The lower bound from seven comes from $K_7$ with $d-6$ private leaves
per vertex. For the upper bound, take a maximum matching among the
selected edges. Its endpoints cover them. Between every two matched
pairs at least one ambient edge is forced. The proof classifies the
possible graphs on these endpoints, then counts the edges leaving
them using the remaining degree at each endpoint. In particular,
two ends of one matched edge cannot have distinct outside partners
via selected edges, since replacing that edge would enlarge the matching.
The [five-page proof account](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/preprints/c8-strong-clique/paper.pdf)
and [Lean theorem with attainment](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Final.lean)
give the remaining cases.

## What changes for longer cycles?

For every $k\ge3$, use $K_{2k-2,k-1}$ and put the same single edge
on the large side, now with $k-2$ private leaves at each hub. The same
parity and proximity arguments apply. The graph has $5k-7$ vertices
and maximum degree $2k-2$. Its edge count is

$$
(2k-2)(k-1)+1+2(k-2)=2k^2-2k-1=B_k(2k-2)+(k-2).
$$

This [family](https://github.com/derekblair/math-proofs/blob/9ab489ab73a57509dbcb0bba3cbeef01f373c80a/research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkBridge.lean#L340)
disproves the proposed endpoint for every such $k$. The triangle at
the new edge keeps it outside the bipartite theorem of
[Cho, Choi, Kim and Park, Theorem 1.3](https://arxiv.org/pdf/2003.10139#page=4).

For $d\ge2k-1$, the original hairy clique has $2k-1$ core vertices
and $d-2k+2$ private leaves per core vertex. Every cycle stays in
the core, and the whole edge set is strong. Counting gives
$\binom{2k-1}{2}+(2k-1)(d-2k+2)=B_k(d)$. At $2k-2$ the bare clique
also has this size and the example above beats it.

**Theorem and remaining question.** The
[general upper bound](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Main.lean#L28)
gives $M_k(d)=B_k(d)$ for $d\ge f(k)$, where $f(k)=4k-2$ for
$3\le k\le9$ and $f(k)=\lfloor22k/5\rfloor-4$ for $k\ge10$.
The [draft six-cycle proof](https://github.com/derekblair/math-proofs/blob/cde0700bbc61b4a6f5a598285bbd78178ca46348/research/dossiers/c6-strong-clique/C6Sharp.lean#L6318)
gives equality from five, and the eight-cycle theorem from seven.

A possible revision of the conjecture for $k\ge3$ starts at $2k-1$.
Does equality hold throughout $2k-1\le d<f(k)$ for $k\ge5$?
This is the remaining interval in the Lean results cited here. The
boundary construction alone gives no upper bound.

*The linked developments and this note were prepared with AI assistance.
The claims concern strong cliques. No priority claim is made.*
