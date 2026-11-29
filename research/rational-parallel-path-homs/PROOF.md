# Exact parallel-path pattern homomorphisms at low dyadic rational cut rank

Input: an n-vertex simple graph G in raw adjacency lists and the given vertex-index order; m edges. Let r>=1 bound the rational rank of each sibling cross block in the prescribed binary interval tree, not a supplied factorization. Fix a pattern of p>=3 internally vertex-disjoint paths between distinct pattern roles a,b, with fixed lengths (at most one length-one path for a simple pattern). Count all homomorphisms, with arbitrary integer unary weights bounded by 2^polylog(n), allowing negative weights, lists, and arbitrary collisions of nonadjacent roles. For any valid uniform exact finite-field square multiplication exponent w in [2,3], the bit bound is

    soft-O(m r + n r^max(w, p - floor(p/2)*(3-w))).

One can use Strassen w=log2(7) unconditionally. The statement also covers fixed one-sums of such blocks, bridges, and cycle blocks, with maximum block exponent. Each rooted profile can be computed at the same asymptotic cost. The main count allows collisions, with an injective K_{2,p} specialization below. No aggregate global priority or end-to-end Lean is claimed.

## Path factors and scalar sibling contraction
Process exact host rank discovery and bad-prime filtering as in Hierarchical C6 Fast Gram Rank. Work at a good prime. For oriented path j with internal unary diagonals D_v, form K_j=A D_1 A ... D_v A, or A for a single edge. Existing Hierarchical C6 Exact Products gives all directed sibling factorizations and diagonals of these fixed-length products in soft-O(n r^w), with maximum stored width R=soft-O(r). Use one bound R for all nodes, padding different path widths with zero columns only when needed. Non-symmetric products are kept in their actual orientation. Independence of internal role sums gives hom polynomial

    sum_{x,y} z_a(x) z_b(y) product_j K_j(x,y).

Handle x=y from the diagonals. Every remaining ordered pair lies across a unique sibling cut (its LCA). Sum BOTH directions separately, with the endpoint weights in the correct role and the correct oriented factorization K_j[X,Y]=U_j V_j^T.

Put s=floor(p/2), t=p-s. Split the p factor coordinates into s and t groups, using any fixed assignment. For shore X and x in X, define F_X(x,I)=product of U_j(x,i_j) in first group, and H_X(x,J) analogously for second group, with I and J lengths s,t. Construct F_Y,H_Y from V_j on Y. Expanding over all indices produces EXACTLY the dot product of

    T_X = F_X^T diag(z_a|X) H_X,
    T_Y = F_Y^T diag(z_b|Y) H_Y.

There is no constraint between internal roles across paths because these are homomorphisms. Swapping endpoints below an orientation is not a replacement for evaluating the reverse-oriented path kernels when unary weights differ. Products may be zero or signed; no zero-dependent branching.

## Sizes and three implementations
Let S=|X|+|Y|. Given R>=1, time here excludes existing factor generation. Multiplication uses square blocking with dimensions rounded up, and padding constants are fixed per p. Each cut costs O(S R^e), e=t+s(w-2)=p-s(3-w), as follows.

* S>=R^s: multiply R^s by at most S by R^t matrices in square blocks of side R^s. Even if a particular shore is small, the number of blocks per input is bounded using S: O((S/R^s)*(R^t/R^s)). Each block costs O(R^(s w)). Thus time is O(S R^(t+s(w-2))). Feature construction costs O(S(R^s+R^t)), and output T has at most R^p entries, both covered because e>=t and S>=R^s. Matrix additions and dot are also covered.
* R<=S<R^s: instead explicitly reconstruct each oriented cross-block K_j using blocks of side R. Cost O(S² R^(w-2)); entrywise product and sum O(S²) adds no larger term. Dividing by S, the exponent bound is R^(s+w-2)<=R^e, since t>=s and (s-1)(w-2)>=0.
* S<R: reconstruct each K_j using S by S tiles instead, padding sides to S and partitioning actual R inner coordinates, for O(R S^(w-1))<=O(S R^(w-1))<=O(S R^e).

Each level has sum of S at most n, and the prescribed hierarchy has O(log n) depth. A usable local variant takes min of the reconstruction and grouped bounds with actual local width, without assuming a supplied factorization or exact small-cut compression. Diagonal summand costs O(n). For fixed p all index widths, polynomial factors and finite-field word lengths are charged; CRT with admissible primes and product above twice absolute output bound gives exact integers. Absolute bound n^k max(1,||z||∞)^k is enough for k fixed pattern roles. Details of selecting good primes are inherited unchanged from the raw factorization package. CRT output fits the bound.

Biased or disjoint cut sizes not an issue: in the upper bound loops for each side are charged S. Powers of R are soft powers of original r since p fixed. No field characteristic assumptions beyond chosen exact multiplication and exclusions from rational factor denominators.

## Where it improves
Direct grouped expansion of R^p columns at each vertex took soft-O(mr+n max(r^w,r^p)); here strictly less rank exponent for p>=3 if w<3. Endpoint singleton scopes already have p coordinates in the generic all-subsets boundary compiler (ignoring unary isolations), which doesn't automatically realize this algorithm. Theta (p=3) has e=w, reaching existing factor/preprocessing floor. For p=4, e=2w-2 (less than 3.615 with explicit Strassen) and larger arities gain linear in p. This is a scope-matched internal comparison, not a claim against every published specialized method. Taking minimum with dense reconstruction can matter at very high r. The same block formula is a fixed arithmetic circuit in vertex unary weights (factor routines use host data only; applying the product recurrence to the variable diagonals does not use weight-dependent factorizations). As previously checked in Block-local Rational-Cut Pattern Counting, reversing this circuit gives all role-conditioned profiles, and block-cut messages combine without assuming injectivity. In the full Möbius transform for injective profiles even one parallel-path pattern may generate other quotient cores, so their cost is not bounded here by the theta baseline.

More generally a rectangular primitive for R^s x R^b by R^b x R^t can replace the square blocking on large cuts, costing S R^(w(s,b,t)-b) when S>=R^b, plus feature construction. It is not an automatic improvement for all S: independent reconstruction must cover the range below R^b, and exact finite-field uniformity must be justified. No speculative rectangular numerical constant included.

## Primary-source comparison and controls
Austrin–Kaski–Kubjas, Tensor Network Complexity of Multilinear Maps (2022), https://theoryofcomputing.org/articles/v018a016/, uses rectangular/square MM on dense host-coordinate separators; that exponent is in n, not sibling rational rank on adjacency-only input. Standard blocking and Strassen are old. Baur–Strassen https://doi.org/10.1016/0304-3975(83)90110-X is old and only supplies the optional rooting transfer. Sparse bounded-degeneracy results https://doi.org/10.4230/LIPIcs.ICALP.2025.124 assume different input restrictions; they need not dominate a growing-cut-rank class with high degeneracy. Primary search did not establish an equivalent published dyadic-rank upper bound; absence of a match is not novelty proof.

python3 verify.py independently checks 180 arbitrary signed block coefficient identities for 3..6 factors (multiple nonuniform widths and grouped layout tiles), and 36 literal exact signed hom counts for theta and four-arm patterns, including asymmetric unary products, both cut orientations and diagonal endpoint coincidences. It uses scalar loops to test the layouts, not to benchmark or reimplement FMM/HODLR. The analytic operand-size proof gives the claimed asymptotic acceleration.

## Genuine injective K2,p, with the same exponent

There is an injective specialization even though general parallel paths do
not have one by this argument. Take each of the p paths to have length two,
so the pattern is K_{2,p}. Require distinct endpoint images x ≠ y by omitting
the diagonal summand. No middle role can map to either endpoint, since it
is adjacent to both and the host is simple. Only coincidences between
middle roles still need to be corrected.

For a set partition π of the p labeled middle roles, give each block B a
single new middle role with unary weight z_B(v)=∏_{j∈B} z_j(v). Requiring
equal images on each block gives the off-diagonal parallel-path sum for
|π| length-two paths. The extra identical copies of edge factors can be
dropped because adjacency entries are 0/1. Multiply each term by the
ordinary partition Möbius coefficient ∏_{B∈π} (-1)^{|B|-1}(|B|-1)!
and sum. For a particular mapping, this sum includes exactly the
partitions refining its equality partition, and so is 1 precisely when
the latter is discrete and 0 otherwise. These are labeled injections,
with all signed or list weights supported.

For |π|≥3 the exponent above is nondecreasing in the number of paths:
an increment changes p−floor(p/2)(3−w) by 1 or w−2. A single kernel
uses a single grouped dot on each cut, at O(SR). Two kernels use
R×R grouped moments (both first and second group have one coordinate);
their global contraction cost is within the existing `n r^w` floor, also
for small cuts by the reconstruction cases above. The partition count
depends only on fixed p. Thus the same bound holds for exact weighted
injective K_{2,p}, and reverse differentiation still yields every
conditioned labeled-role count. For unweighted p≥3, divide the integer
labeled count by 2·p! to get non-induced copies; the two shores are
distinguished by their sizes within the selected edge set. Compute this
integer division after CRT, not over potentially bad characteristics.

The underlying distinct-common-neighbor identity is classical, not a
novel biclique-counting identity. For example, Yang et al.,
[(p,q)-Biclique Counting and Enumeration for Large Sparse Bipartite
Graphs](https://pmc.ncbi.nlm.nih.gov/articles/PMC10008723/) use binomial
common-neighbor enumeration on bipartite hosts. The contribution here
is the raw dyadic rational-cut parameter and the lower exponent of its
contraction, including signed weighted role lists on general simple
hosts. No corresponding published bound was located in this search.
The independent `verify_injective.py` compares partition contributions
to literal signed injections, including dense, sparse, empty and
complete hosts, zeros in the lists, and small prime reductions.
