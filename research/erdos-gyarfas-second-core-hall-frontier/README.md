# The short-power frontier from exact local stars and typed face cuts

For finite connected simple cubic polyhedral maps on closed surfaces,
the [Hall-face theorem](hall/PROOF.md) gives a 4-, 8-, 16-, or 32-cycle
on the projective plane with at most six bare second-core vertices,
or the torus or Klein bottle with at most four. There is no original
order cap. A bare vertex is outside facial triangles in both rounds of
the contraction, as defined in the proof.

The supporting packets are the [dirty-star bounds](dirty/PROOF.md),
the [first integer fusion](fused/PROOF.md), and the
[projective five-bare extension](bare5/PROOF.md). All are included
with their exact immutable inputs and logs. Run `sh replay.sh`.
The two triangulation censuses and all integer/Farkas certificate
checks regenerate without a numerical optimizer. The topology is a
written proof, not end-to-end Lean. This remains a scoped theorem.
