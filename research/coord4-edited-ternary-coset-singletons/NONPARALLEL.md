# Singleton sketches with nonparallel affine pieces

Write T for ternary addition with the single input cell (0,0) given output 3 instead of 0. Inputs are lists A,B over F_3^d and C over {0,1,2,3}^d, with at most n distinct vectors per list after deduplication and d=O(log n). A YES asks for a literal coordinatewise output T(a,b)=c. Write π(c) for c with 3 projected to 0. For any (a,c) the only possible b is π(c)-a; for any (a,b) the only possible c is T(a,b). The same key properties hold for any fixed subrelation of ternary sum a+b+c=0, after replacing c by -c.

Context: [Majdoddin, arXiv:2610.17420v1, Proposition 20.15](https://arxiv.org/html/2610.17420v1#S20.SS5) identifies this problem with the four functional exceptional four-letter orbits and gives an O~(n^1.95) algorithm when one input is a single affine coset. The sibling proof of the O~(n^1.861) singleton sketch is reused here. Neither the present extension nor that result settles arbitrary-list T. No same-scope nonparallel recognition algorithm was found in focused primary-source search, which is not an exhaustive novelty proof.

## Supplied pieces of arbitrary directions

Suppose the algorithm is given affine flats U_i=y_i+V_i, indexed by i=1,...,m; their orientations, sizes and intersections can all differ. Let Q_i=|U_i|, H_i=|U_i\B|, U=∪_i U_i, and H_out=|B\U|. For piece i and each coset r+V_i, put A_{ir}=A∩(r+V_i) and C_{ir}={c∈C : π(c)−y_i∈r+V_i}. Define

    X_i = ∑_r |A_{ir}| |C_{ir}|
        = |{(a,c)∈A×C : π(c)−a∈U_i}|.

Exact class assignment by RREF gives X_i and the piece membership count |B∩U_i| in O~(n) per piece. Track whether each b lies in any U_i, and handle B\U exactly by enumerating (a,b) and looking up T(a,b) in C. For piece i one may instead enumerate its X_i arithmetic candidate pairs and verify exact local matching and actual membership in B. This is deterministic O~(X_i) after class assignment. It does not enumerate holes. Or run the singleton sketch for host U_i, on B_i=B∩U_i, with s_i=ceil(Q_i^.139). Its costs are as follows:

- Each c contributes to at most one class for this piece. The fingerprints have ℓ=ceil(log_3(12 s_i)) and exponent bound O(Q_i^.861) on the number of reduced monomials, by the bounded-degree calculation in the singleton proof. Coefficient and sketch summation cost O~(nQ_i^.861).
- There are O(n/s_i) batches from large classes and each transform costs O~(Q_i). Their total cost is O~(nQ_i^.861).
- Decoding trials are O~(X_i/s_i), since for each a in a class with m_r≥s_i outputs there are at most 2m_r/s_i batches. The small-class direct checks cost O~(ns_i).
- Hole subtraction costs O~(nH_i): enumerate b∈U_i\B and a∈A, compute exact c=T(a,b), and subtract the selected total and bits for that c at a, only if the exact output was present. An arithmetic alias π(c')=π(c) is neither subtracted nor accepted unless it is the same output. If this branch is chosen with a large Q_i, enumerating its whole flat costs O~(n+H_i) since Q_i≤n+H_i.

Because A is deduplicated, |A_{ir}|≤Q_i, so X_i≤nQ_i without any disjointness hypothesis. Thus the sketch costs O~(nQ_i^.861+nH_i), and one obtains total

    O~(nm + n H_out + ∑_i min{X_i, nQ_i^.861+nH_i}).

The minimum can be chosen using the class histogram and H_i; no expensive branch must run before the comparison. If a YES exists, at least one piece procedure (or the direct outside phase) sees one true witness, and the success guarantee of that piece alone gives constant success for the full algorithm. Every accepted answer is a fully checked literal witness, so true NO has no error. Choices and transforms use exact ternary arithmetic, exact set dictionaries and O(log n)-bit indexing.

In particular, if Σ_i Q_i≤Kn and all Q_i≥Q0, then Σ_i Q_i^.861≤Q0^(-.139)Σ_i Q_i. This yields O~(n²/Q0^.139+nΣ_i H_i+nH_out) with *no* constraint on overlaps or directions. If the flats are disjoint, Σ_i H_i+H_out=|B△U|. If instead their maximum point multiplicity is κ, holes are charged at most κ times. The direct outside phase only charges each uncovered point once. Taking all affine (or affine-with-small-holes) pieces to have polynomial size yields a uniform exponent saving even when no common large period subspace or low-dimensional global affine hull exists.

## Finding hidden nonparallel pieces

Here the host pieces are not supplied. Promise that B is a disjoint union of unknown full affine flats U_i of size Q_i≥Q0. No conditions depend on A or C. These are explicit, model-theoretic promises on B; the search never assumes one solely from input size.

For an anchor a∈B, define its ternary line star F(a)={x∈B : −a−x∈B}. If x≠a, then a,x,−a−x are three distinct, collinear points (they form the affine line of direction x−a). For x=a the condition holds automatically. Every flat containing a lies in F(a).

### No transversal line

If every complete ternary line in B is contained in one hidden piece, F(a) is exactly the piece containing a. Compute it with one scan and membership lookups. Check that it has at least Q0 points and has size equal to the size of its affine hull (rank calculation), then remove it. The no-transversal condition remains true on the union of remaining full pieces. Repeating discovers all pieces deterministically in at most n/Q0 scans, or O~(n²/Q0) time. Coupled with the previous theorem, this gives O~(n²/Q0^.139) time with no declared host, for arbitrary nonparallel hidden directions.

### Sparse transversal lines

More generally, suppose that for every a∈U_i the number r_a of star points outside U_i is less than Q_i/3. Let F be an anchor's star, Q=|U_i|, r=|F\U_i|, and let V_i be the tangent subspace of U_i. For shift t∈V_i, U_i+t=U_i and |F△(F+t)|≤2r. For shift t∉V_i, these two flats are disjoint, and |F△(F+t)|≥2Q−2r. Since r<Q/3, this proves the exact separator

    t∈V_i  if and only if  |F△(F+t)| < |F|.

This criterion can be evaluated by scanning F and using a dictionary. For discovery, form F by one scan as before. If it is already affine, F=U_i under the promise: F contains U_i and has size less than 4Q/3, too small to contain a larger affine flat. Otherwise sample independent uniform x from F and test t=x−a by the separator. The kept shifts are exactly those from U_i, uniform over V_i conditional on acceptance. Every hyperplane of V_i is missed by one draw with probability less than 1/2, since (2Q/3)/(Q+r)>1/2 of F maps into V_i outside that hyperplane. There are fewer than Q≤n hyperplanes. O(log n) draws span V_i except with probability ≤n^-4, with a sufficient constant. The affine span candidate is a + span(kept shifts). Verify its size is at least Q0 and at most the remaining point count, and enumerate it to check exact containment before removal. On success it is U_i. Removing entire other pieces cannot introduce any new star points outside the anchor's own piece, so the invariant persists. Union bound over all anchors gives success with probability at least 1−n^-3. The preprocessing is O~(n²/Q0) and the decision time is O~(n²/Q0^.139) on successful discovery.

Both recognition variants can be run without trusting the promise. If no verified flat of minimum size Q0 is found at the current anchor, retain the entire remaining tail R and brute-force its pairs with A, then use the sketch on already verified, disjoint pieces. A failed promise or failed randomized discovery cannot cause a false YES or omit the tail. This gives the general fallback bound O~(n²/Q0^.139+n|R|) for that run, after at most 1+n/Q0 anchor scans; it becomes quadratic when no large useful piece is found. On the sparse-transversal promise, rare fallback contributes negligible overhead in expectation, so the same expected promised bound holds; the decision's YES error is still the singleton sketch's independent one-sided error. This is not a worst-case subquadratic claim for unstructured B.

### Examples and literal controls

Pairs of coordinates for a quotient label can be chosen from {0,1}^r, a cap in F_3^r: the third point of a line through distinct labels has a 2 coordinate. For each distinct label take any orientation of an equal-sized flat in the common remaining coordinates, and every completed line stays inside a piece. As a more explicit rich family, take the remaining coordinates as F_{3^k}² and use different graph slopes y=λx. A nonparallel example with actual sparse transversals uses exactly three labels 0,1,2 and three different scalar slopes 0,1,2 on F_3^k. For given anchor, two points across the other two slopes are uniquely determined by the sum equation (the other two direction spaces are complementary). Thus there are exactly two star points outside the anchor flat, sufficient when k≥2.

The standalone Python replay verifies literal membership and tensor sketches on distinct directions, a 54-directed-transversal example, actual overlap with a doubly charged hole and extra point, and a false-promise run which recognizes one flat before using tail-only verification. It is not a Lean proof or performance benchmark.
