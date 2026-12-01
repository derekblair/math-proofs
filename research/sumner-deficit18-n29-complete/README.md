# Deficit 18: complete order 29 and every order above it

If an oriented tree of order n has a leaf whose parent has at least n−18 arcs pointing opposite the leaf edge, it embeds in every tournament on 2n−3 vertices for n≥29. This is a restricted embedding theorem, not a result about every order-29 tree.

For n≥30 use the [verified host-57 and above family](https://github.com/derekblair/math-proofs/tree/45b3b6362c54fc2f755479d928b433386423f64a/research/sumner-deficit18-n30-complete/). At order 29 the host is 55. Normalize up to reversal to a hub with 11 inward branches and a reserved outgoing singleton. The [positive-inward proof and exact census](../sumner-deficit18-n29-positive-orbits/README.md) handle all positive inward excess and count **155,109,798,497** qualifying classes up to isomorphism and global reversal. The earlier deficit-17 theorem covers higher overlaps. The remaining shapes have 11 incoming singleton leaves and 17 outgoing vertices.

Use the sufficient direct-arm median-order test with unchanged outward roster. Actual host-55 replay verifies 93,110,487 of all 93,114,621 raw direct-arm misses across 22 shapes and 216,939 groups using 4,129,877 model checks. Python expands the full 33 residual profiles into 4,134 distinct words; an independent JS test confirms they all fail the direct-arm condition. At actual host 55 the adaptive core proof covers the full 4,134: 1,403 from `[4,12]` and `[4,4,4,4]`, and 2,731 from `[16]`. Every residual certificate checks h+L+R=55. The vertex-28 fixture tests the actual core-reference bit.

Run `bash check.sh` with Node.js and Python 3. This is written median-order reasoning with exact finite replay, not Lean certification, an unrestricted Sumner result, or a priority claim.
