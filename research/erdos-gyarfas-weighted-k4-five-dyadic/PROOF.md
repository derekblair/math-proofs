# A sharp weighted tetrahedron threshold for cyclic triple covers

Assign positive integer edge lengths to K₄. Use the length-preserving cyclic three-cover defined by arbitrary voltages in Z/3, possibly disconnected. **If at least five of the seven base circuits have power-of-two length, every such cover has a simple power-of-two cycle.** Four is not sufficient: the example below gives a complete lifted spectrum without a power of two. Among the five orbits of four prescribed dyadic circuits, precisely three still force a dyadic cycle in every such cover.

The edge lengths may be realized by subdividing the edges before taking the cover, with the total voltage moved to one edge of each subdivision path. The theorem is about simple cycles after that expansion, not about arbitrary closed walks or minimum-degree-three counterexamples. Nontrivial subdivisions have degree-two vertices. It is distinct from [the singly-subdivided tetrahedron theorem](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/), which treats that special unweighted graph over all abelian voltage groups. Here the weights are general and the voltage group is only Z/3. This is a local result for the [Erdős–Gyárfás campaign](https://ems.press/content/serial-article-files/52107).

## 1. Normalize and isolate the residual voltages

Use the edge order 01,02,03,12,13,23, and order the seven circuits as 012,013,023,123,0123,0132,0213. Their unsigned edge-use vectors are rows of a fixed zero-one matrix. The first three edges are a tree, so a vertex-potential change makes their voltages zero, leaving three ternary digits. If any prescribed dyadic circuit has voltage zero, it lifts as a simple cycle of unchanged length and we are done. Otherwise enumerate the 13 nonzero digit vectors up to simultaneous sign, which gives an isomorphic cover by inverting every fiber label. For five chosen circuits there are three cases up to vertex relabeling (0-based circuit indices):

```
(0,1,2,3,4) : (1,1,1)
(0,1,2,4,5) : (1,2,1)
(0,1,4,5,6) : (1,2,0), (1,2,1)
```

For each residual, enumerate all simple circuits in the 12-vertex lift. Record the actual simple circuit and a six-vector counting how many lifted edges project to each base edge. The verifier independently enumerates them literally in the indicated lift, so length equalities never substitute for actual simplicity.

## 2. Reduce infinitely many dyadic length vectors to a finite check

Fix a prescribed circuit subset. Let A be its unsigned edge-count matrix and let b be its vector of dyadic lengths. To test whether b is realizable, use rational elimination in Aw=b: solve for the six edge lengths in terms of b and the free coordinates. Fourier–Motzkin elimination on the six strict inequalities w_i>0 produces strict homogeneous linear inequalities in b alone. In the five-circuit cases the kernel is one-dimensional, so it is enough to compare each lower bound for the free coordinate to each upper bound. In the four-circuit cases do this twice. This is a test of positive real feasibility, sufficient for integer weights as well. All resulting primitive integral inequality coefficient vectors have ℓ₁ norm <8 in the forcing cases.

Write each coordinate b_i as a power of two. Sort the exponents and subtract their common minimum. Cap every consecutive gap at 3; gaps of size at least 3 define boundaries between blocks. In each block the internal exponent differences are unchanged. For any feasibility inequality in b, inspect its highest block with nonzero contribution. The contribution there is a nonzero integer multiple of the smallest power in that block, whereas the absolute sum of all lower terms is at most the ℓ₁ coefficient norm times the highest power below the gap. Because the gap is at least 3 and the norm is less than 8, the highest block determines the sign. Zero blocks stay zero under re-expansion. Hence every strict inequality, including its failure at equality, has the same truth value in the compressed profile and in the original.

A lifted circuit with count vector v is a uniform witness whenever v=yA for an integral nonnegative y supported on a single block, and y·b is a power of two in the compressed profile. The count identity makes the original weight exactly y·b regardless of the free edge lengths, and uncapping only scales that block's contribution by a power of two. The verifier computes v=yA over Q, explicitly checks the nonnegative integer coefficients and the one-block power-of-two test, and finds such a circuit for every feasible profile in every forcing case. For five chosen circuits the check visits 17,641 distinct labeled profiles, with 367 feasible profile/gain pairs across the four residuals. Positivity of the original integer edge lengths and at least three edges in the compact simple cycle assure that any dyadic output already has length at least four.

## 3. Four chosen circuits: three forcing patterns and two failures

The four-subset orbit representatives are
```
(0,1,2,3), (0,1,2,4), (0,1,4,5), (0,1,4,6), (0,4,5,6).
```
The second, fourth, and fifth force a power-of-two cycle by the same compressed-profile check; the other two do not. For four triangles, assign edge lengths (1,1,6,6,1,25) and normalized gains (1,1,1). The seven listed base lengths are (8,8,32,32,38,28,14), and the lifted spectrum is
```
14,24,28,40,46,48,50,52,66,70,72,74,78,90,96,104,114.
```
For the pattern (0,1,4,5), assign edge lengths (5,1,1,2,2,24) and gains (1,1,0). The base lengths are (8,8,26,28,32,32,6) and the lifted spectrum is (6,24,26,28,48,72,96). Neither spectrum includes a power of two. These examples disprove the stated forcing properties only, not Erdős–Gyárfás.

Run `python verify.py` with SymPy. The rank, incidence identities, and feasibility coefficients use exact rational arithmetic; the only unbounded step is the proved gap compression. There is no end-to-end Lean formalization and no guarantee for iterating these covers over a general graph.

## 4. Five circuits do not survive two successive cyclic triple covers

For edge lengths **(1,8,3,119,4,5)** in the same order, the base lengths are (128,8,16,128,128,18,134): exactly five are dyadic. Give the star edges zero voltage and the chords 12,13,23 respectively voltages (0,1), (1,0), (2,0) in (Z/3)². The resulting nine-sheet cover is connected, since those gains generate (Z/3)². Quotienting by either coordinate subgroup shows it is a composition of two cyclic triple covers. Yet its 36-vertex weighted core contains no simple dyadic cycle. This separation is about two cover steps, not a contradiction to the one-cover theorem or to Erdős–Gyárfás, since the expanded counterexample has degree-two vertices.

The independent `python verify_nine_sheet.py` searches exactly the eleven lengths 4 through 4096 that are powers of two, bounded by 36·119=4284. It preserves a visited set of the actual lifted vertices. Every cycle has a root whose base index is the least that occurs, and a deck translation sends that root to its zero fiber, so four root choices suffice. A separate C++ search returned the same negative result before the standalone replay was written.

## 5. The one-step guarantees hold for arbitrary three-sheet covers

An arbitrary three-sheet cover permits edge permutations in S₃, rather than just translations in Z/3. First normalize the star tree to the identity using independent relabelings of the four fibers. If a prescribed dyadic circuit has a fixed point in its permutation product, it lifts unchanged through that sheet. Otherwise the permutation product of each prescribed circuit is a three-cycle and has even sign. Take the signs (as F₂ values) of the three normalized chord labels. The seven circuit sign forms are the seven distinct nonzero linear forms on F₂³, since the triangles and squares respectively contribute the three singles and triple, and the three pairs. At least four prescribed circuits therefore span their dual: a proper subspace has at most three nonzero vectors. Their even signs force all three chord permutations even. Hence all labels lie in A₃, which acts on the three sheets as cyclic translations, and the preceding proof applies. The displayed cyclic counterexamples remain counterexamples even in the more general model.
