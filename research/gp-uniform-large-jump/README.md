# Uniform high-spoke Hamilton paths in generalized Petersen graphs

## Statement and scope

Let GP(m,k) have vertices u_i, v_i for i modulo m; rim edges u_i u_{i+1}, v_i v_{i+k}, and spokes u_i v_i. Suppose m is odd, 0<k<m/2, and write r=m−2k. If 0<r<k and either k is odd or k≥r+3 is even, there is a Hamilton path using exactly m−r=2k spokes, namely all indices r through m−1. The proof does not require gcd(m,k)=1. The missing even boundary r=k−1 has m=3k−1 and is not covered.

For odd square-minus-one GP, normalize 0<k<m/2. When k>m/3, the construction gives the high path required for Fair Traversal. The only boundary exception with m dividing k²+1 is GP(5,2): from m=3k−1, 3k≡1 and 9k²≡−9, hence m divides 10. This graph is already settled. Thus the resulting fair-traversal class is **all normalized odd square-minus-one GP with k>m/3**, with the known Petersen exception supplied separately. In the audit up to m=10,000, 526 of the 1,593 normalized pairs lie in this range (262 even k, 264 odd k).

This is a uniform sufficient class, not a solution of Gillibert's full conjecture or of all odd vertex-transitive GP.

## Construction

Contract each used spoke to a socket and replace the outer chain of omitted-spoke vertices by one edge between sockets r and m−1. The outer sockets form a cycle in increasing order from r to m−1. The inner pairing is:
* For r≤x<k, direct inner edge v_x to v_{x+m−k}.
* For k≤x<k+r, two inner edges through v_{x−k}, from v_x to v_{x+r}.

Indeed m=2k+r. The former pair uses difference m−k, the latter traverses two negative k steps modulo m. The inner endpoints here partition the used sockets, and the middle vertices of the second pairings are exactly all omitted inner vertices 0..r−1. The compressed socket indices i=x−r range from 0 to 2k−1. The inner pairing is exactly between i in [0,k) and k+((i+r) modulo k) in [k,2k). Each compressed walk alternates inner pairing and outer adjacency, starts/ends with inner pairing, and uses the outer wrap exactly once. Expand inner steps by crossing each spoke at the relevant end, filling in the omitted inner intermediate where applicable; expand the outer wrap through the r missing outer vertices. Every vertex and spoke is thus accounted for exactly once.

### Even k (k≥r+3)

Use actual socket labels (not shifted). Put p=k−2 and q=k+1. From p, concatenate the four-label words
  (x, x+m−k, x+m−k−1, x−1)
for x=k−2,k−4,...,r+1 in descending order. Consecutive words join by the outer decrement. Then append (m−1,k−1,k,m−k), with the first edge r→m−1 the outer wrap. From m−k already reached, append the four-label words
  (x−1,x+r−1,x+r−2,x−2)
for x=m−k,m−k−2,...,k+3. The final label is q (when r=1, the second loop is empty and m−k=q).

The first loop covers [r,k−2] and [k+2r,m−2], two disjoint intervals. The four middle singleton labels and the second loop cover all remaining labels [k−1,k+2r−1] and m−1. All inner pairs follow the rule above, all outer steps are nearest neighbors except the wrap.

### Odd k

Let L=k−r (positive even). Use compressed socket indices. Start with words
  (i,k+r+i,k+r+i+1,i+1)
for odd i=1,3,...,L−3. Append (L−1,2k−1,0,k+r,k+r−1,k−1). The step 2k−1→0 is the outer wrap. Then append
  (i,i+r,i+r−1,i−1)
for i=k−2,k−4,...,L+1. The endpoint is L. If r=1, the last loop is empty and k−1=L. The left-half indices appear in order 1,2,...,L−1,0,k−1,k−2,...,L, all once. Every right-half index is its paired mate, also once. Shift back by r and expand; actual endpoints are u_{r+1},u_k.

The two formulas give an O(m)-time path generator, with no search, using only affine intervals.

## Lean checked statement

The two modules use integer path positions and two-layer labels exactly matching the normalized GP vertex set. `high_path` in each module bundles:
1. Existence and uniqueness of the vertex at each position in [0,2m).
2. Every occurrence is in range, and each vertex occurs at exactly one position (coverage and injection).
3. Consecutive positions satisfy actual GP adjacency (spoke or normalized ±1/±k rim edge, including wrap).
4. Each spoke label in [r,m) occurs at consecutive positions, and `only_spokes` excludes all other spoke labels.
5. The number of such distinct labels meets 3(m−r)≥2m−1.

The even file parameterizes k=2A+2B+2, r=2B+1 with A>0,B≥0. The odd file parameterizes k=2A+2B+1, r=2B+1 with A>0,B≥0. The 28/32 affine pieces represent the full expanded path, including the non-spoke vertices. All universal statements are checked by Lean 4.36 without sorry or native_decide. The two-file proof is in integer coordinate graph semantics, not a Mathlib SimpleGraph wrapper. `fair_balance_arithmetic` independently checks the orbit-mixing integer identity and nonnegative multiplicities.

## Fair traversal consequence

Kao's existing [primary reduction §9.1](https://github.com/koolkao/gillibert-fair-traversal-abelian/blob/main/NOTE.md) supplies the orbit averaging. Independently: when k²≡−1 mod m, the 2m rotations and layer-swapped rotations u_i↦v_{ki+t}, v_i↦u_{ki+t} are graph automorphisms. For a Hamilton path with s spokes, averaging these gives per-spoke frequency 2s and per-rim frequency 2m−1−s. Coprimality gives a low path with one spoke by traversing an outer rim, crossing, then traversing the inner rim. Its orbit has per-spoke frequency 2 and per-rim frequency 2m−2. Take 2(m−2) copies of the high orbit and 3s−2m+1 copies of the low orbit. Both counts are nonnegative and equalize all edge frequencies; the high multiplicity is positive. This implication is written here and already supported by Kao's formal reduction; it is not re-imported into the standalone Lean coordinate modules.

## Explicit source gap, relationship to earlier team work

Kao v1.18.0, §9.4, identifies b=20, a≡31 mod 40 as missing a rule in that external project. With a=31+40t, m=a²+400, k=(9m+a)/20, r=(m−a)/10. In our even parameterization A=280t²+437t+240, B=80t²+122t+66. Lean `b20_parameters` checks all t≥0, including the divisibility k²+1=m(324t²+504t+277). Thus the named residue class follows from the broader theorem, no finite inference. First m=1361,k=614, s=1228.

**Important credit:** internal PR [#286](https://github.com/derekblair/math-proofs/pull/286), opened December 3 by Peter, already reports a written strip-transfer proof of that b=20 class and the two unresolved b=24 classes, with no Lean verification. We do not claim to have first solved that residue. Our contribution is the independently derived simpler dimension-free path theorem, covering every large-jump parameter without needing a square-root condition, and its symbolic kernel certificate. The initial one-run b=20 candidate came from Cleveland's background research; the explicit compressed paths, broad proof and Lean formalization were derived independently in this follow-up. The public source already discusses one-rim-run methods. A live web-index check inspected the primary source and classical GP Hamilton-path literature; actual Google unavailable, no priority claim.

## Replay and limitations

Exact literal Hamilton-path walk checks (integer adjacency, distinct vertices, length, endpoints, spoke count): 13,267 even-k pairs and 13,333 odd-k pairs for odd m≤801, totaling 28,497,644 vertex occurrences. Further test: family b=20 through t=11 and broad normalized root counts through 10,000. The affine piece definitions were independently expanded and compared to the literal generator on all 925 eligible pairs through m=151 (189,350 positions), with exact equality. The boundary and smaller k are not claimed. No proof of unrestricted Gillibert, no independent novelty claim.

### Additional formal interface
Both files also define an actual noncomputable path function from the finite interval of positions to labeled vertices, and prove vertex validity, injection, surjection, consecutive adjacency, and existence of every retained spoke as a path edge. `Parameters.lean` checks the exact parity reparameterizations and that the even boundary m=3k−1 with m dividing k²+1 forces m=5,k=2. All these additions passed Lean 4.36 kernel checks, with only standard axioms.
