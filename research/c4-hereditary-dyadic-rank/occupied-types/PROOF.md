# Exact C4 on ordered adjacency lists with one-sided occupied cut types

Input and output are unchanged from the exact unit-weight simple-graph C4 counter in PR #182: a graph in adjacency lists, with vertex labels in the given order, and the scalar number of unoriented simple 4-cycles, chords allowed. Use the fixed balanced recursive bisection of this order. At a split S=L⨿R, let s=|S|, m_S the number of edges induced by S, d_S the binary rank of B=G[L,R], and r_S the smaller of the numbers of distinct rows and columns of B, counting the empty type if present. No decomposition, tags, width, or rank bound are given. There is a deterministic exact algorithm with bound

    Õ(m+n+Σ_S min{s³, s·2^d_S, m_S r_S + s r_S²}).

The sum can run over all internal nodes of the fixed tree, though the implementation prunes subtrees where dense powering wins. In particular Õ(m+n) is guaranteed whenever every split has r_S≤log^O(1)n, including hierarchy rank exceeding any fixed times log n. This is an additional promise of the same adjacency access and same exact output; not an unrestricted runtime record. The sparse graph comparator Burkhardt–Harris, https://arxiv.org/abs/2303.06090, has deterministic O(m δbar+n), where δbar is the average over edges of the smaller endpoint degree. The exact ordinary dense comparator is adjacency-matrix powering. The prior PR #182 gives roughly m+n2^d for d=max d_S via integer Walsh transforms. Rankwidth and ordinary exact low-rank factoring are prior; no priority claim for occupied types or these matrix identities.

## Local contraction with actual type dimensions

The block decomposition of adjacency A=[[X,B],[Bᵀ,Y]] gives

    tr(A⁴)=tr(X⁴)+tr(Y⁴)+4(||XB||²+||BY||²+⟨XB,BY⟩)+2tr((BBᵀ)²).

Choose the smaller occupied side by counting both sides' exact neighborhood types. Swap sides if needed, so B=UVᵀ with U the |L|×r one-hot membership matrix of left types and V the |R|×r right incidences to one representative of each left type. Sort neighbor lists first and intern them by a deterministic trie keyed by integer neighbor labels; scanning, sorting and interning uses Õ(m_cut+s) with no dense bit vectors or hash collisions. Empty lists map to the same empty type. Construct V by zero initialization followed by setting entries from representatives' adjacency lists. Space O(sr) for this local kernel, in addition to edge lists.

Put L₀=XU, R₀=YV, D=UᵀU=diag(type sizes), and P=VᵀV. Then XB=L₀Vᵀ and BY=UR₀ᵀ, so the four outputs are

    ||XB||²    = ⟨L₀ᵀL₀,P⟩,
    ||BY||²    = tr(D R₀ᵀR₀),
    ⟨XB,BY⟩   = ⟨UᵀL₀,R₀ᵀV⟩,
    tr((BBᵀ)²) = Σ_ij D_ii D_jj P_ij².

The cross term follows by cycling the trace tr(V L₀ᵀ U R₀ᵀ); no quadratic or independence approximation occurs. L₀ is accumulated by one scan of the internal left edges; R₀ by adding an r-vector for each oriented internal right edge. The needed transposed contractions cost O(sr²) by exact row outer products. Grouping UᵀL₀ is one pass over its vectors. All entries/intermediates are O(log n)-bit nonnegative integers, and the four local results are degree ≤4 polynomially bounded. The global correction for repeated opposite vertices is (tr(A⁴)−2Σ_v deg(v)²+Σ_v deg(v))/8, by inclusion–exclusion on the two opposite equalities and the eight walks per unoriented cycle.

The per-node edge/vertex partition setup is shared across competing engines, total Õ(m+n). Dovetail at constant factor among exact local rank-Walsh, occupied type, and whole-node cubic powering kernels; interrupt initialization loops in bounded primitives and do not allocate a huge array in one charged operation. If cubic powering finishes first, it gives the entire trace in this node and descendants need not run; otherwise recurse after the chosen correction. Over all levels each edge lies in a processed induced subgraph at most O(log n) times, and node sizes per level sum at most n. These prove the bound. The small Python control compares occupied formulas to the prior Walsh and a separate enumerator, not benchmark-scale kernels.

## A strict parameter separation (same access and exact output)

Take s a power of two and r=ceil(log₂² s)≤s/2 for large s. Each 2s-vertex component has left and right perfect matchings with index-adjacent matched pairs. For the cross matrix, assign left vertices types i mod r. Represent the right columns by the r singleton masks and s−r all-ones masks. Join left type i to a column iff its bit is one. The root block contains an identity r×r minor and has rank r, but has exactly r distinct rows. All descendant cuts in that component have rank ≤1. Its global adjacency rank is ≥2s−2r over F₂ by subtracting the rank-2r cross perturbation from the invertible matching matrix. Take one component for m=Θ(n²), or s consecutive identical components for n=2s², m=Θ(n^1.5); all occupied widths ≤r and all intervening cuts are empty. A constant fraction of edges have both endpoints of degree Θ(s), by the all-ones columns, so δbar=Θ(s). The new bound is input-linear up to logarithms, whereas the old Walsh trace branch's 2^r is superpolynomial and its cubic fallback on each full component does not give an input-linear bound. The construction separates these general parameter guarantees, not the possibility of other hand-specialized algorithms for these example graphs (indeed the repeated right columns are obvious).

Replay with CPython 3.10+ via python3 -B -I -c 'import runpy, sys; sys.path.insert(0, "."); runpy.run_path("replay.py")'. Checks 520 graphs against literal unoriented counts and all four local Walsh terms, plus four high-rank structured controls against a separate codegree formula. It does not implement production data structures/dovetail or Lean verification.
