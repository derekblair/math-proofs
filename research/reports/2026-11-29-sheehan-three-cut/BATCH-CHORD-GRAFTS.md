# Admissible chord grafts impose even attachment and a cofactor recurrence

Let B₀⊂B₁ be nonempty admissible blue matchings relative to a fixed protected red edge, as in [the chord cofactor criterion](CHORD-LAPLACIAN.md). Write O=B₀ and N=B₁\B₀ for the old and added chords. Their endpoints are disjoint.

## Even attachment on every added chord, in any batch

Take the interior arc between the two endpoints of an added chord, using the linear order obtained by cutting at the protected edge. Neither endpoint belongs to O, so the old active endpoints in that arc comprise whole old endpoint runs. Each run is even, so the total is even. An old chord with both endpoints inside contributes two, one that crosses the added chord contributes one, and no others contribute. Thus *each added chord crosses an even number of old chords*. This holds for a batch of arbitrary size, without any supposition that its members can be added individually or that the added endpoints themselves are admissible.

Consequences:
* No old–new bridge is possible if the old crossing graph is connected. Every new induced component has an even-size cut to the old graph; if it is attached, use another crossing edge plus paths on the two sides to bypass any chosen crossing edge. In particular a passing connected old crossing graph can never extend to a bigger crossing tree. No leaf graft onto the old graph can occur, even if added in parallel.
* If both the old and the full crossing graph are connected, let q be the number of attached new vertices and t the number of new induced components. Every new component is attached, so t≤q. Let c be the number of cross edges and β the cycle rank. Then c≥2q and β(full)−β(old)=β(new)+c−t≥q. This is a forced cycle-rank increase, not a parity conclusion.
* In the separated alternating odd/odd/even family there is an additional elementary restriction: each removed red edge gives one selected endpoint on either shore, and all blue edges stay on a shore, so the selected number of blue chords on each shore is equal. Any legal batch therefore adds an equal number on the two shores. Single grafts there are impossible irrespective of parity.

## Exact symmetric elimination of a batch

Use F₂ throughout. Root the full crossing Laplacian cofactor at an old chord. In old-root-removed versus new order, write
```
         [ A   B ]
  K  =   [ Bᵀ  C ] .
```
Here A contains the diagonals from the new neighbors of old vertices; C is exactly the Laplacian of the *induced* new graph (the even attachment makes its extra diagonal contributions vanish). Let R=ker C and choose a complement U, with C_U the restricted symmetric form. The radical property implies C_U is nonsingular: a vector in U orthogonal to U is automatically orthogonal to R, hence to the whole space, so it is zero.

Let B_R and B_U denote B on these spaces. Eliminate C_U by binary Schur complement. The cofactor is nonsingular if and only if:

1. The attachment map B_R maps the new Laplacian kernel injectively into old syndromes. If it does not, a nonzero vector from R already lies in the cofactor kernel.
2. The symmetric form A+B_U C_U^(-1) B_Uᵀ, restricted to ker B_Rᵀ on the old coordinates, is nonsingular.

For the second equivalence, the reduced block matrix has equations D x+B_R y=0, B_Rᵀ x=0. Under injectivity, im B_R is exactly the orthogonal complement of ker B_Rᵀ in the standard bilinear pairing. Thus a nonzero x in the radical of the restricted D is precisely an obstruction, and x=0 forces y=0. The choice of complement does not affect the final criterion. Equivalently, before deletion of the root the syndromes are even-weight vectors on O (each column of the cross block has even weight), and root deletion is injective on that even subspace. In particular dim ker C≤|O|−1. For each induced new component its all-one vector lies in ker C, so the parity signatures of new components on the old chords must be independent. A connected batch can still fail the second test even after passing the kernel obstruction.

This recurrence suggests targeting admissible batches with independent attachment signatures and a nonsingular residual form. It does not provide such a batch in an arbitrary quartic graph. In particular the exact examples below show that neither odd total count nor degree-two monotonicity can be assumed.

## Independent batch replay

`node batch-graft-schur-replay.js` compares the recurrence to full binary rank in 3,000 abstract cases with even cross columns and 972 genuine admissible inclusions from four separated fixtures. All attachments had even crossing counts and all rank outcomes agree. Of the 972 actual inclusions, 633 fail the attachment-kernel condition directly. These finite checks complement the algebra; the batch theorem is not Lean-formalized.


## Exact deletion restriction: a crossing leaf is never removable

A single chord pq, with p before q, can be deleted from an admissible endpoint roster while keeping all remaining runs even **if and only if** p and q lie in the same original active run and their positions within that run, counted from 1, are odd and even respectively. Distinct runs would each lose one vertex, and the even pieces left in either run cannot add up to an odd length. Within one run, deletion leaves three pieces, possibly empty: before p, between p and q, and after q. Their lengths are all even precisely under the asserted positioning.

In particular q−p−1 in the compressed active order is even. The number of chords crossing pq equals this number modulo 2, because an inside chord accounts for two interior endpoints and a crossing chord for one. Hence every legally deletable chord has even crossing degree, and every legal one-chord addition has even crossing degree in the resulting diagram. There is no legal leaf graft, even when the crossing graph is a tree. No odd-degree chord can be the last chord in any construction by individually admissible augmentations.

## Legal one-chord graft recurrence

Let N be the crossing neighbors of the added chord, and root its cofactor at the new vertex. Then tree parity is det₂(L_G+diag(1_N)). There is a direct forest expansion even over the integers: remove the graft vertex from a spanning tree, resulting in a spanning forest of G; every component D of that forest must have exactly one graft edge to one of the |D∩N| choices. Conversely, the forest together with one chosen such edge per component gives a spanning tree. Thus the parity of the new tree count is the parity of spanning forests in which every tree component meets N in an odd number of vertices. Under legal addition |N| is even, so only forests with an even number of components contribute. The case |N|=0 never passes if the old graph is nonempty.

If N={x,y}, the count mod 2 is the number of spanning two-forests separating x and y, equivalently the number of spanning trees of G after identifying x and y (retain parallel edges, ignore loops). To see the equivalence, identify x and y in a separating two-forest; conversely, lift a tree in the contracted graph, which has one fewer edge than a tree on G and cannot contain an x-to-y path or cycle as either would become a cycle in the contracted tree. If G is a tree, the condition reduces to d_G(x,y) odd by deleting one of the unique path edges. None of these recurrences gives monotonicity of passing under legal addition.

## Exact small obstructions

All protect the numeric wrap edge of their displayed red cycle.
1. For n=8 with blue factor (5,7,1),(6,3,0,4,2), the matching [(1,5),(2,4)] and its one-chord extension with (3,6) are both admissible. The crossing graph changes from two isolated vertices (0 trees) to a path (1), so a legal degree-two graft can create a pass.
2. For n=10 with blue factor (0,3,7),(4,8,5,1,6,2,9), the matching [(2,6),(3,7),(5,8)] and its extension with (4,9) are both admissible. The crossing graph changes from triangle (3 trees) to diamond (8), so a legal degree-two graft can destroy a pass.
3. For n=6 with blue triangles (0,2,4),(1,3,5), each protected edge has 4 passing admissible matchings, because the graph and colored cycle are rotation invariant. Thus global XOR of passing matchings is not identically 1.
4. Even in the separated odd/odd/even family, take n=12 and blue components (0,2,4),(6,8,10),(1,5,9,3,11,7). The exact protected crossing-cofactor count is 20 (three two-chord candidates and seventeen four-chord candidates). This separately rules out the simple odd-total parity claim restricted to the hard family.

Lean 4.34.1 source `EvenGraftObstructions.lean` counts crossing spanning trees directly via all fixed-size edge subsets and connectivity flood, rather than using modular elimination. The 12-vertex count was independently cross-checked via GF(2) elimination in V8. The four finite kernel theorems use only propext; no sorry or native_decide. Combinatorial semantics and universal graft recurrence are written, not formalized. No Sheehan resolution.

