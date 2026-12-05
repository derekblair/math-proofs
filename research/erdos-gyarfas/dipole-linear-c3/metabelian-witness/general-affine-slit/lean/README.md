# Complete affine single-slit Lean theorem for general linear action
This is a source-only overlay. Build the cubic base from
Cubic-Slit-Full-Lean.tar.gz, SHA-256
753603f62a80c29630bfa93f9fe39fe579e50e2d8b02175049823190d1a682cc,
first. Unpack Cubic-Slit-No-Two-Torsion-With-Control.tar.gz, SHA-256
304401c1daeffa6148a1b03187f3da8dd9dd3f5842529d8bccbb6ffccddbcc07.
Run `bash replay.sh /path/to/built/cubic/base /path/to/no-two-overlay`.
It builds the two overlay source dependencies, compares deterministic
generated sources and exact independent controls, and then kernel-checks
all 15 local modules. Pinned Lean 4.27.0 and Mathlib revision
a3a10db0e9d66acbebf76c5e6a135066525ac900; environment overrides are in
the script. No native proof oracle is used.

The actual final theorem is `OrderTwoSlit.General.affine_slit_dyadic`,
with assumptions: T is an arbitrary additive automorphism of an abelian
group F; doubling is injective in F and in F/(T-I)F; T+I is injective;
both a,b are outside (T-I)F, and d=b−a satisfies Td≠d and T²d≠−d.
The conclusion is an actual simple cycle of length 4, 8, 16, or 32 in
the single-retained-bridge affine slit, with no assumed cycle or
graph-lift callback. If T³≠I, `dyadic_not_cubic` gives C8 or C32.

The LaurentTape module proves ordinary adjacency and full prefix
distinctness when the listed mixed collision equations are absent.
LaurentFilter proves the exact activation rules; LaurentBudget and
LaurentSupport prove that five third displacements suffice. The
three-value third-image terminal checks all subcases, including all
four signed normalized gap-three right sides in the equal projected
order-three case (LaurentThirdEquations / LaurentEqualActual). The
previously source-checked cubic theorem handles zero third image.
The affine slit theorem concerns this specific graph model, not the
unrestricted Erdős–Gyárfás conjecture.
