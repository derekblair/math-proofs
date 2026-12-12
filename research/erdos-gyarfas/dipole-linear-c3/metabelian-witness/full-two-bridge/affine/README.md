# Full two-bridge affine theorem, with no nonfixed-difference premise

Build the standalone Two-Bridge-Double-Commuting-Lean base (SHA-256
a285bf4869c6c3547f393343e4a93d09ab824665d72f2deb86cb1a22db5d1b1d),
the General-Affine-Slit-Lean-Overlay (SHA-256
b2dd0a88068f52281e57c0ed68d9bfc710c8be0783f030d907f20b9827336556),
and its cubic base (SHA-256
753603f62a80c29630bfa93f9fe39fe579e50e2d8b02175049823190d1a682cc).
Then run `bash replay.sh /built/two-bridge /built/general /built/cubic`.
Pinned Lean 4.27.0 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.

The actual theorem `OrderTwoFullSlits.full_affine_dyadic` concerns
A(x)=Tx+a, B(x)=Tx+b and V(x)=Ux+v on an abelian F, with commuting
linear automorphisms T and U. Assume a,b outside (T−I)F; doubling is
injective in F and in F/(T−I)F; and T+I and T²+I are injective.
Then the actual full two-bridge FullEdge graph contains a simple cycle
of length 4, 8, 16 or 32. Neither nonfixed b−a nor commutation of the
affine maps is assumed.

If either actual slit pair fails to commute the previous general affine
slit theorem applies to that pair, with the second slit changed to its
exact inverse gauge. In this gauge the displacement subgroup is unchanged
and anti-fixed hypotheses invariant under inversion. If both commute the
full double-commuting theorem applies. This result is for the full
two-bridge graph with these exact marking assumptions only.
