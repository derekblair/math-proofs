# Six-mark proper cuts with four shared marks

Assume a robust marked cubic-tree quotient with six mark groups.
A proper cut has a mark confined to each shore. For a proper cut
with four shared marks, the two exclusive mark subtrees are
disjoint. Their connecting path has a conditioned endpoint
profile at each end, obtained by forcing the exclusive load to zero.

The [thin endpoint and propagation proof](thin/PROPER-FOUR.md)
handles a thin endpoint and also a connector of at least two
edges with two rich endpoints. For a one-edge connector with two
rich endpoints, an H endpoint meets any rich endpoint, leaving
only two V-only endpoints. The [corrected vertical proof and census](vertical/MONO.md)
derives the finite V-only classification. Every one of the 160
correct fixed-p, full-v endpoint profile orbits intersects every
relative opposite orbit. The independent literal check covers
309,120 ordered pairs with relative permutations; the
[ordinary Lean finite terminal proof](lean-terminal/VPAIR.md)
uses only 22 minima and tests 7,656 intersections. The endpoint
generation and thin closure are C++ with written reductions;
this is not an end-to-end Lean result.

Combining this with the earlier proper-cut results with at most
three shared marks, any remaining robust six-mark obstruction
has no proper cut. In a tree this means its six mark-spanning
subtrees pairwise intersect and hence have a common vertex.
The common-center problem is not fully proved. This is a
structural restriction, not a solution of the full conjecture.

Run `./replay.sh` to regenerate the large catalogues from the
adjacent five/four-mark sources and replay the complete case.
Optional arguments: the absolute paths to the pre-generated
ordinary thin and ordinary full catalogue, respectively. Their
hashes are checked. `FAST_TERMINAL=1 ./replay.sh` runs just the
literal terminal differential and ordinary Lean checks against
the committed endpoint table. The full C++ computations may
take a long time.
