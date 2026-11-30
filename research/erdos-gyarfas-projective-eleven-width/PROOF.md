# Effective width bounds for projective maps with facial lengths 5–11

For a finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane, with facial lengths 5 through 11, either it has C8, C16 or C32, or its face-width is at most 3 and its primal edge-width is at most 14. If all its pentagons are dirty in the dual, the latter bound sharpens to 11. This is a partial result at face length eleven, not the unrestricted projective-plane question.

Suppose the three target cycle lengths are absent. The [eleven-face disk theorem and clean-wheel test](../erdos-gyarfas-innermost-triangle-eleven-face/PROOF.md) show that all nonfacial dual triangles are essential and that there is at least one: if all were facial, the positive Euler characteristic would contradict the entirely clean wheel test. The embedded curve along any nonfacial dual triangle meets the primal graph in exactly three edge interiors, so face-width is at most 3.

For primal edge-width, choose independently either endpoint on each of the three crossed primal edges and replace the within-face portions by shortest boundary paths between the corresponding chosen endpoints. The homotopy inside each facial disk and cancellation of half-edge traversals give an essential closed primal walk, as in the [endpoint argument](../erdos-gyarfas-projective-essential-triangles/PROOF.md), Section 3. Each embedded dual triangle crosses three distinct primal edges; hence the endpoint choices are independent. A shortest essential closed primal walk always contains an essential simple cycle of no greater length, since splitting at repeated vertices preserves its nonzero homology class as the sum of the subwalk classes over F₂.

For two distinct edges of a face of length d, the highest possible sum of the shortest boundary distances over the four endpoint pairs is:
    
    d             5   6   7   9   10  11
    sum maximum   7   10  11  15  18  19

The table is checked in ordinary Lean by enumerating both edge slots up to cyclic rotation, and independently in Python. Every endpoint pair in one face occurs twice among the eight assignments for the dual triangle. Thus averaging bounds one essential walk by floor((19+19+19)/4)=14. If all pentagons are dirty, positive Euler characteristic forces at least one pentagon: the simple triangular dual has Σ(6−degree)=6, so not all degrees can be at least six. Choose a nonfacial dual triangle at this dirty pentagon. The same averaging now gives at most floor((7+19+19)/4)=11.

In particular face-width ≥4 or edge-width ≥15 suffices for C8, C16 or C32 under the stated face-length cap. [Culus's earlier projective result](https://arxiv.org/abs/2610.26403) allows arbitrary facial lengths, but requires face-width at least 3 and edge-width at least 48 (46 with an alternate path convention) for a contractible cycle of length a power of two at most 128. The bounded-face result here has different hypotheses and does not assert contractibility of the obtained cycle. The curves and graph construction are written, while the finite scalar table and averaging are kernel-checked.
