# Exact four-cycle counting with hereditary dyadic cut rank

Input: an ordinary adjacency list of an undirected simple graph, with numbered vertices. Use the public fixed balanced bisection tree obtained by recursively halving the vertex index interval. No chart, decomposition search, rank oracle, or extra graph data is required. At node S with children L,R, put d_S = rank over F₂ of adjacency block B=G[L,R], and d=max_S d_S. The result also works for a supplied balanced vertex split tree, but that is not needed for the fixed tree formulation. For exact (not necessarily induced) 4-cycle counts deterministically, the bound with elementary matrix multiplication is

    Õ(m+n·2^d).

The additive overhead per node of size s is Õ(min(s³,s·2^d_S)), in addition to the input processing Õ(m+n). No value of d is needed. For d≤(1/2)log₂n and m=Θ(n^1.5), or d≤log₂n and m=Θ(n²), the bound is Õ(m). No rearrangement of the input is assumed.

## Exact one-node mathematics

In block notation the adjacency on S is A=[[X,B],[Bᵗ,Y]]. Expanding the squared Frobenius norm of A² gives

    tr(A⁴)=tr(X⁴)+tr(Y⁴)
           +4||XB||²+4||BY||²+4⟨XB,BY⟩+2tr((BBᵗ)²).

All norms and inner products are ordinary integer Frobenius ones. Thus no separate combinatorial treatment for closed walks with repeated vertices is needed. Globally a simple cycle has 8 walks; other walks are exactly those with equal opposite vertices. Each of the two equality types has Σ_v deg(v)^2 walks, and their intersection has Σ_v deg(v). The answer is (tr(A⁴)−2Σ_v deg(v)^2+Σ_v deg(v))/8.

Write q=2^d_S. Find row and column tags a_i,b_j in F₂^d_S with B_ij=a_i·b_j mod 2. This uses binary row-basis selection with one distinguished pivot column per accepted independent row. The known pivot incidences uniquely fix the candidate tag for a new row. Check every explicitly listed entry against the tag, and compare the candidate degree with the actual degree. The degree is (|R|−F(a_i))/2, where F is the integer Walsh transform of the current column-tag frequencies. An edge mismatch is explicit; if there is none and degrees disagree, surely some missing edge has predicted entry 1, located by scanning columns. In either case a mismatching column lies outside old pivots and extends the pivot restriction bijectively when the actual new row is appended to the basis. Earlier exact coefficient tags are zero-extended. At most d_S sweeps of columns and Walsh rebuilds, plus all listed edge and row bookkeeping, cost Õ(m_cut+s+q) for d_S=O(log n); deterministic membership dictionaries are sufficient. The regime d_S above that is handled by early pruning below.

For ||XB||², each row i of X contributes its histogram H_i of neighbor tags on L. For right tag b, (XB)_ij=(deg_X(i)−Walsh(H_i)(b))/2. Take its square and sum against right tag frequencies. Symmetrically handle ||BY||². This costs Õ(m_internal+s q) including scans of internal edge lists. For the mixed term, group indices by occupied tags (a,b). Writing XBu(i,b) for the common value of (XB)_ij at that i and any j with tag b, and BYv(a,j) similarly, the contribution of a tag pair factors:
    
    Σ_{i:a_i=a} Σ_{j:b_j=b} XBu(i,b) BYv(a,j)
    = (Σ_{i:a_i=a} XBu(i,b)) · (Σ_{j:b_j=b} BYv(a,j)).

Compute the first factor by a histogram H_a of destination tags of all oriented X edges whose source tag is a. Its value is (Σ H_a−Walsh(H_a)(b))/2. Symmetrically for the right factor (using symmetry of Y). With at most min(q,s) distinct source tags on either side, the transforms and dot require Õ(sq) operations in addition to edge scans. For the alternating term, if F is the Walsh transform of right vertex tag frequencies, then (BBᵗ)_{ik}=(|R|−F(a_i)−F(a_k)+F(a_i+a_k))/4. Square and weight using only pairs of occupied left tags, at most min(q,s)²≤sq. All arithmetic is exact O(log n)-bit integers in the executed low-rank branch; division is only by fixed constants where exact.

## Pruning and global cost

For a node of size s, build the chart one pivot at a time and stop if the next pivot would make q> s², before allocating the next Walsh table. If this happens, compute the entire local trace cubically, and stop descending there. The spent chart effort is bounded by Õ(m_cut+s³), since the previous table never exceeds s²; if the true q does not exceed s², construction and the cut correction have total overhead Õ(sq). This is an adaptive deterministic implementation of the stated minimum bound, with no supplied value of d. Each original edge is scanned at most O(log n) levels. The sparse edge-list setup cost is allowed once at each visited node: group edges within each child, with cross edges handled at their split.

At each depth, node sizes sum to at most n, so the overhead is Õ(n2^d) per depth. For cubic powering use exact integer dot products; all executed operations on an O(log n)-bit word RAM cost polylogarithmic time. The replay intentionally uses scalar arithmetic on small graphs, not a wall-clock benchmark.

## Scope and comparators

The hierarchy can hold while global adjacency rank is linear, over the same F₂. Let s=2^d with d≥2. A component comprises two s-vertex shores, each with a perfect matching; across the shores use the parity of tag inner products, with every nonzero tag used once and one repeated nonzero tag per shore. This cross matrix has rank exactly d because all unit vectors occur on both sides. Every vertex has degree between s/2 and s/2+2: for its nonzero tag, among the full vector space precisely half have dot product one, and replacing the zero tag raises the degree by at most one. In the given index order each component is a dyadic block of size 2s, each shore occupies one child, and every matched pair is a bottom sibling. All proper descendant cuts have cross rank at most one; all cuts between components have rank zero. The whole adjacency of each component has GF₂ rank at least 2s−2d, since its invertible block-diagonal perfect-matching matrix is perturbed by a matrix of rank 2d. The total graph therefore has rank at least n(1−d/s), and its bipartite double cover has the original adjacency as biadjacency, of that same rank. This separates the exact global rank hypothesis; it does not exclude every earlier noisy-rank or other structural algorithm.

One component gives a dense near-linear example; taking s components gives n=2s², m=Θ(n^1.5) and again near-linear complexity. In both cases the average degeneracy δbar=(1/m)Σ_{uv∈E} min(deg u,deg v) is Θ(s). The exact deterministic adjacency-list algorithm of Burkhardt–Harris (https://arxiv.org/abs/2303.06090) uses O(mδbar) time. Our bound beats that expression by a polynomial factor on these examples using the same adjacency-list access and exact scalar output. The fixtures separate the two proven guarantees, not all algorithms' actual performance: one could exploit the supplied order or components with other structural methods. The main algorithm itself does not demand disconnected graphs or near-regularity. Generic dense matrix powering is another same-output comparator; we claim no unconditional improvement for unrestricted graphs.

Rankwidth parameterization itself is prior: Korhonen–Sokołowski (https://arxiv.org/abs/2402.12364) gives adjacency-only O_k(n^(1+o(1)))+O(m) for fixed k with fixed logical predicates, hiding parameter dependence. This is an important fixed-width comparator, not an explicit growing-d coefficient for this exact scalar count. Rankwidth uses child versus full complement cuts, not sibling cuts, and usually allows choosing a decomposition. HODLR block power identities are likewise prior (https://sma.epfl.ch/~anchpcommon/publications/cime.pdf). The specific reduction uses grouping by occupied tags and integer Walsh transforms for parity cut entries, not a claim that no faster structure-sensitive result exists.

## Reproduction and what is checked

- `python3 -I replay.py` compares all three undirected cycles per four-element set against the Walsh result on 520 graphs and five high-rank structured fixtures. It checks the cut charts and the mixed-term contraction separately.
- `python3 check_sparse.py` checks the adjacency-edge implementation in `dyadic.py` against direct codegree enumeration. It covers all 1,100 labeled graphs through five vertices, 450 larger random graphs, and the adaptive rank cutoff. `dyadic.py` also reads `{"n":4,"edges":[[0,1],[1,2],[2,3],[0,3]]}` from stdin and emits the exact count.
- `TaggedBlock.lean` proves the full mixed-term regrouping (including the outer indexing by both tags) with ordinary Lean 4.27.0 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900. It uses only standard axioms. This is not an end-to-end formalization of matrix powering, chart construction, or running time, and no wall-clock speedup is claimed.
