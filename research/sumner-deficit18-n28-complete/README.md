# Deficit 18: complete order 28 and every order above it

If an oriented tree of order n has a leaf whose parent has at least n−18 arcs pointing opposite the leaf edge, it embeds in every tournament on 2n−3 vertices for n≥28. This is a restricted embedding theorem, not a result about every order-28 tree.

For n≥29 use the [verified host-55 and above family](https://github.com/derekblair/math-proofs/tree/ec1a0a583c185f358bf2193942bfdf85bdf20dcf/research/sumner-deficit18-n29-complete/). At order 28, the host is 53. Normalize up to reversal to a hub of 10 inward branches and a reserved outgoing singleton. The [positive-inward proof and exact census](../sumner-deficit18-n28-positive-orbits/README.md) handle all positive inward excess and count **155,109,450,426** qualifying classes up to isomorphism and global reversal. Higher qualification overlaps lie in the earlier deficit-17 family. The zero-inward words have 10 incoming singleton leaves and 17 outgoing vertices.

The sufficient direct-arm median-order test applies as in the previous order. The actual host-53 run verifies 93,110,487 of 93,114,621 raw direct-arm misses across 22 shapes and 216,939 grouped profiles, using 4,129,877 exact model checks. Python expands the 33 residual profiles into 4,134 distinct words; a separate JS predicate confirms each fails the sufficient direct-arm test. All 4,134 then embed by adaptive checks at actual host 53, including every 2,731-word `[16]` residue. The aggregate checks h+L+R=53, the vertex-27 bit fixture, and zero open cases.

Run `bash check.sh` with Node.js and Python 3. This is written median-order reasoning with exact finite replay, not Lean certification, an unrestricted Sumner theorem, or a priority claim.
