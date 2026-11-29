# Eight crossing edges and a complementary cycle of length at most twelve

**Theorem.** Let a finite simple 4-regular graph have a specified Hamilton cycle R. Suppose its complementary 2-factor consists of two cycles, and exactly eight edges join their vertex sets. If one of the two complementary cycles has at most twelve vertices, there is a second Hamilton cycle using two, four, or eight crossing edges. The other cycle can have arbitrary length. Cut labels may be colocated. No support-density or matching-number hypothesis is needed.

This removes the separate support condition of the [eight-cut support theorem](sheehan-eight-support.md) for all these short-side cases. It does not settle the unrestricted eight-cut case or the general conjecture.

## 1. Literal short-side supports

Call the short side X. Its blue edges are the cycle C_n. Its red internal edges are a spanning linear forest with four components: these are the four successive pieces of R along X after crossing edges are removed. Thus this forest has n−4 edges disjoint from the edges of C_n and max degree two, with no cycle. Conversely the finite test includes every possible such local red forest. It chooses n−4 chords, rejects cycles and degrees exceeding two, and chooses the lexicographically first representative under the dihedral symmetries of C_n.

At vertex v there are 2−deg_red(v) red cut labels available, in all eight. The red forest gives one perfect matching P of them, pairing the two endpoint labels on each piece (a singleton has two colocated labels). Every relabeling of the same physical port pairs gives an equivalent problem, so a canonical order of port labels suffices.

On this actual side X enumerate **every** spanning path and spanning two-path cover, with every allowed label choice at their endpoints. Their complements are not required to be forests. This is a finite edge-subset test: a cover by k disjoint paths including possible singletons has n−k edges, max degree two, and consists entirely of paths. Each vertex's deficit 2−deg_cover(v) must be filled by cut labels incident with it. Record the matching on each such chosen subset of exactly 2k ports. Any literal opposite-side covering with the same singleton pair gives a two-crossing global Hamilton; any different opposite pairing on a supported four-label set gives a four-crossing one.

## 2. Forbidden closure parities on the arbitrary side

Let Y be the other complementary cycle, which is not size-limited. Assume R is the only all-eight Hamilton and there is also no two- or four-crossing Hamilton. Use the [same closure notation and parity identity](sheehan-eight-support.md) on Y. For a completion M of the eight labels, let A(M) be the parity of decompositions with all four artificial edges in one cycle, s_i the parity with edge i alone, and y_ij|kl the 2+2 parities.
```
s_0+s_1+s_2+s_3 = 0,
y_ij|kl = A+s_i+s_j                 over F₂.
```
This is [Thomason's multigraph same-pair parity](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), with labeled parallel edges allowed. If M contains a loop, its A parity is zero anyway: a four-cover pairs the two colocated labels together, so M cannot close it into a Hamilton. Treat every split bit as zero for a loop; no looped multigraph theorem is needed.

For any M, if X supports the singleton endpoints of its i-th artificial edge then s_i must vanish. If either four-label block of a 2+2 split has no matching that is both different from its own artificial pairing and incompatible with every actual X two-cover on that block, then that split parity must vanish as well. These are necessary: a nonzero split parity has a literal decomposition behind it. For four labels, compatibility means **different** matching, because exactly then the alternating union is connected. This certifies which split bits must be zero with no structural assumptions on Y beyond the graph setup.

Enumerate the 16 choices of singleton parity bits and set A=1. If none obeys these local restrictions and the displayed identities, call M forbidden. Every forbidden M has A(M)=0 on the hypothetical Y. This is a necessary test only, so it remains sound even if it allows split patterns no physical graph can realize.

## 3. What exact finite fact closes a short-side case

Let H be the 105×105 symmetric binary connectivity matrix of perfect matchings on eight labels: H[M,N]=1 iff their alternating union is a cycle. Let x_Y[N] count modulo two the literal Y partitions into an internal spanning Hamilton and a four-path cover of matching N. Then A=H x_Y. Because Y is itself a blue Hamilton cycle, the red reference Y cover gives one such partition; its complement is forced. By uniqueness of the all-eight reference with X's fixed red cover, A(P)=1.

For **every** tested X through length nine, the row H[P] is an exact GF(2) sum of rows H[M] with M forbidden. This gives A(P)=0, contradiction. For lengths ten through twelve the second computational form of the same test is used: restrict all rows to the forbidden coordinates, and form the span of rows indexed by nonneighbors of P. For any reference matching Q adjacent to P, the condition of only one all-eight Hamilton means x_Y[Q]=1 and other P-neighbor coordinates of x_Y vanish. So if A vanished on the forbidden positions, the restricted row H[Q] would belong to that span. The C++ replay checks that it does not, for each of the 48 possible Q. Neither form of the proof needs any enumeration of Y, any assumptions on its support graph, or a six-crossing splice. An input with another all-eight cycle already satisfies the conclusion.

The root replay checks the following complete local orbit counts:

| Number of vertices in X | Literal forest orbits |
|---:|---:|
| 4 | 1 |
| 5 | 1 |
| 6 | 6 |
| 7 | 29 |
| 8 | 242 |
| 9 | 2,273 |
| 10 | 25,325 |
| 11 | 311,279 |
| 12 | 4,182,205 |

Every orbit through nine has a witness using at most eight forbidden rows. The Python replay constructs and **rechecks** the XOR identity against the actual generated connectivity matrix, and asserts the orbit counts. It performs its test for the whole class rather than for only one cut-label assignment or a sample of spanning paths.

A useful independent short certificate is that the entire row code of H has size 256 and the weights are one zero, 105 of weight 48, and 150 of weight 56. Thus forbidding **any 58 completions** already kills all nonzero A. This alone suffices for n≤8 in the replay; some n=9 cases need the row witness. `SheehanEightProfileCode.lean` regenerates the matching matrix in Lean, checks it against the literal cached rows by kernel reduction, and checks row-span membership and weight distribution, using no native-decision axiom. The graph-to-parity argument and the small-side orbit/projection tests are written/independent exact computations, not a full Lean formalization.

## Reproduction and scope

- Run `python3 sheehan-eight-short-side-replay.py` for lengths four through nine and every short-side row witness.
- For length ten, compile `g++ -O3 -std=c++17 -DNO_SIX sheehan-eight-ten-blue-coarse.cpp -o ten` and run `./ten`. Its exact terminal line is `TERMINAL 25325 refs 1215600 residual 0 min 28`. All 1,215,600 ten-length reference checks passed on two replays. The transcript SHA-256 is `0a7ac3c342233e9bd20024c7c5bd929466f75ef87694b9036aed9fa09f42c67e`. This generator was independently calibrated against the Python procedure at length nine.
- For length eleven, compile the same source with `g++ -O3 -std=c++17 -DNBLUE=11 -DNO_SIX sheehan-eight-ten-blue-coarse.cpp -o eleven` and run `./eleven`. Two separately executed runs of the same core program produced identical logs, ending in `TERMINAL 311279 refs 14941392 residual 0 min 22`. Their SHA-256 is `a8b5c478fa5636adf263894509ed2ed6ca3aa79543bed8cd7041c2d1a4aa6dab`. Across lengths four through eleven there are 16,279,488 reference-matching cases. No step assumes the availability of a six-crossing splice.
- An independently implemented Burnside check, `g++ -O3 -std=c++17 sheehan-eleven-burnside.cpp -o burnside && ./burnside`, verifies the size-eleven orbit count without choosing canonical representatives. It finds 6,825,379 admissible literal forests and 2,069 fixed by one reflection. No nonidentity rotation fixes a seven-chord set, and all eleven reflections are conjugate, giving exactly 311,279 orbits.
- For length twelve, compile the forward transfer with `g++ -O3 -std=c++17 -DNBLUE=12 -DNO_SIX -DFILTER=1 sheehan-eight-twelve-blue-transfer.cpp -o twelve`. Its terminal fields before the machine-dependent time are `TERMINAL 4048632 refs 194334336 residual 0 min 28 filtered 133573`. The normalized transcript (strip the final ` secs ...` field from each line) had SHA-256 `32cb0b88fe394ffb92df8e8b476202fe9270a4d0da9513c20b24f92f6ef7b702`. The filtered 133,573 plus 4,048,632 parity-tested representatives exhaust all 4,182,205 orbits. The filter uses only the neighborhood linear-forest theorem below.
- The exact `sheehan-eight-twelve-burnside.py` independently counts all 4,182,205 literal shore orbits without a canonical representative rule: inclusion–exclusion gives 100,254,201 forests fixed by identity and the other terms are invariant unions of chord orbits. The cross-check `g++ -O3 -std=c++17 -DNBLUE=12 -DNO_SIX -DFILTER=0 sheehan-eight-twelve-transfer-crosscheck.cpp -o twelve-check && ./twelve-check` compares all literal one- and two-cover support bits against the exhaustive edge-subset procedure for the first 256 unfiltered orbits. All 256 match.
- The independently written full-partition replay `sheehan-eight-nine-blue-independent.py` tests n=9 by a different argument with 840 shared local decomposition parity coordinates per Y. It checks each of the 48 possible compatible reference matchings separately for all 2,273 arms (109,104 systems). It uses only completions disjoint from the reference Y matching, so every possible colocated pair is avoided without knowing the Y graph. The analogous independent tests through n=8 covered 13,392 systems. Neither method uses a six-crossing splice.
- The unrestricted [Sheehan conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/LovaszPlummerConjecture.lean#L92) remains open. In the exactly-eight-crossing, exactly-two-complementary-cycle setting, a hypothetical uniquely Hamiltonian example must now have both complementary cycles of length at least thirteen and both singleton-support graphs and their complements admitting perfect matchings. No claim of research priority is made.


## Forward transfer and local pruning at length twelve

The faster literal evaluator makes each internal edge decision when its
smaller endpoint in the fixed cycle labelling is processed. At a vertex
it chooses zero, one, or two incident edges to later vertices, respecting
degree ≤2 and the union-find acyclicity condition. At the instant the
vertex is finished, its degree deficit cannot change, and must lie
between zero and the number of available cut labels. The terminal
total deficit is two or four. Acyclicity then gives exactly one or two
spanning paths, with singletons allowed, and the endpoint-label matcher
turns them into supported port matchings. In particular no reported
support is spurious. Completeness follows from following the choices
of any valid path cover in order, though under-approximation alone would
already be sound for the zero-residual proof: omitting actual X supports
can only allow more possible Y decompositions.

If a shore vertex has no cut labels, its four neighbors lie on this
shore. The induced graph on those neighbors is fully known from the
literal input. The [local triangle theorem](sheehan-triangle-overlap.md)
rules out a triangle, four-cycle, or degree-three vertex in such a
neighborhood for any hypothetically uniquely Hamiltonian graph. In
the code, four or more neighborhood edges force a cycle on four
vertices; the explicit triangle test covers cyclic triples with only
three edges. Thus each filtered shore is already impossible in a
counterexample, irrespective of the unbounded other side.

## Separate quantitative refinement for intersecting support

In the setting with arbitrary side lengths and a unique all-eight reference, if the decomposable singleton support on one side Y is pairwise intersecting (no two disjoint supported label pairs), there are at least **ten distinct four-edge crossing sets**, each realizing a Hamilton. This is independent of the short-side condition.

On Y every completion has at most one allowed nonzero singleton split bit; their even sum forces them all zero. Every odd Y completion therefore supplies all three 2+2 splits. On X the three 2+2 bits have sum A, so an odd completion supplies at least one. Across all odd Y completions, for each four-label block S record the set B_S of artificial pairings observed there. Every such occurrence forces a Y cover on S different from that artificial pairing. If no global four-splice uses S and X has any cover on S, both support sets on S must be the same singleton matching. Therefore a proposed X split with artificial pairing p on S **requires** a four-crossing splice on S whenever B_S together with p contains all three matchings. For each odd X completion the actual global set of splicable blocks must contain every required block in at least one of its three split terms.

The independent exact `sheehan-eight-support-count-replay.js` rebuilds the matching matrix by composing partner involutions, checks 8,256 affine profile pairs with odd all-eight pairing, and branches on those three terms. No set of at most nine blocks satisfies the constraints. This is a lower bound, not a claim that ten is optimal. Without intersecting singleton support this counting refinement is not asserted. In the dense-complement formulation, it also applies when one support complement is intersecting and there is no common two-crossing splice.
