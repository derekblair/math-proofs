# Order-68 noncyclic abelian puncture obstruction for R(3,12)

No induced 53-vertex subgraph of a triangle-free Cayley graph of
Z17 × Z2² has independence at most 11. Together with the separate
cyclic-parent proof, this excludes **all abelian Cayley parents at
order 68**: an abelian group of order 68 is a product of cyclic order
17 and one of the two abelian groups of order four. It does not
exclude nonabelian Cayley parents or improve the overall Ramsey interval.

Represent elements by 4a+b for a∈Z17 and b a two-bit vector. Addition
is modular on the first coordinate and XOR on the second. A connection
set is a union of unordered inverse classes and excludes zero. There
are 35 such classes (three singletons and 32 pairs). It suffices to
consider triangle-free maximal connection sets; adding allowed edges
keeps the induced witness triangle-free and can only lower independence.

A putative induced 53-vertex witness comes from deleting 15 points.
If d is the parent degree, summing the ≥d−11 lost neighbors over the
retained points gives 53(d−11)≤15d, hence d≤15. If the parent has an
independent 15-set then the mean size of its translated intersections
with any 53-vertex set is 15·53/68>11, already impossible. All parent
sets violating one of these filters are safely discarded.

The first finite enumeration uses forbidden singleton/pair/triple
inverse-class masks arising from triangles through zero. The
second uses explicit adjacency rows and translations, rejects a
triangle if the zero row meets its translate by one of its
own neighbors, and independently performs binary independence
recursion. Both give the identical 96 labelled candidate masks
before symmetry reduction. Multiplying the Z17 coordinate by a
nonzero element and permuting the three nonzero vectors of Z2²
are automorphisms. Canonicalization under these operations leaves
three explicit reps, 1233424, 34476560, and 606110230.

For every parent independent 14-set W, a deletion set D of size 15
must satisfy |D∩(W+a)|≥3 for all translations a. The sum of the
nonnegative excess above 3 is exactly 14·15−3·68=6. Consequently
every nontrivial character has |D̂(χ)Ŵ(χ)|≤6, by convolution and
the triangle inequality on the nonnegative excess. Parseval requires
sum_{χ nontrivial}|D̂(χ)|²=68·15−15²=795. The exact certificate
gives an independently validated W for each χ
(repeats are permitted). Sum the individual upper bounds
36/|Ŵ(χ)|². All three sums are <335, a contradiction.

The character χ_(a,b) on (x,y) is exp(2πiax/17)(−1)^(b·y).
We compute squared Fourier modulus by a sum over ordered pairs
of witnessed points; the sign from the second coordinate selects
the appropriate lower or flipped upper rational cosine endpoint.
The cosines are certified by alternating Taylor bounds with a
rational bracket for π from Machin's identity. The diagnostic
energy upper bounds, rounded upward, are 119.87, 139.78, 334.71.
No floating point participates in the checks.

Replay: `sha256sum -c MANIFEST.sha256 && sh replay.sh`. This is
independent exact computation and a written proof, not Lean.
