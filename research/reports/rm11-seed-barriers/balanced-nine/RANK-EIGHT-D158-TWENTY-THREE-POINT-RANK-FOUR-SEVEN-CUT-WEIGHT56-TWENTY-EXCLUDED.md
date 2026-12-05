# Distance 158: the rank-four, weight-56 seven-cut is impossible with twenty corrections

This concerns only the weight-136, rank-eight, 23-point residue of Lou–Xu–Wang Open Problem 1. A direct exact finite check excludes twenty corrections when the minimum cut has size seven, rank four and centered weight 56. Counts sixteen and eighteen are not excluded here.

The 25 normalized signed centered low charts fall into two pure linear classes, of sizes ten and fifteen and centered peaks +40 and −40. The replay checks the class maps explicitly. For each representative and each allowed interior or transverse radical, separately enumerate the two projected signed half-mass and occupancy arrays. At twenty corrections the signed budget leaves no correction on the zero set of the centered chart. Both half XOR sums must vanish. The transforms of the support and ordinary half therefore have residues 2 and 0 modulo 4, respectively. The ordered pair of spectral tests for a radical mate constrains the two transforms jointly; a trie intersects the finite allowed pairs before the lift.

Each surviving projected row is lifted to actual sites in the seven-dimensional ambient chart. For an interior radical the three remaining high directions use exact Walsh column menus, with affine shears fixing occupied anchors and a change of high basis ordering the three axes. The transverse radical uses explicit signed high masks, again after choosing occupied anchors by an affine shear. The lift tests the exact signed palette, half XORs, quadratic rank six and the polar support and sign conditions.

All 12 scopes terminated in a clean extraction and build: 192 projected rows, 14,960,256 complete lifts reported and zero pinned rows. No opposite-mean test was needed. Decode and extract `w136-m23-min7-r4-u56-k20-0004.tar.gz.b64`, then run `bash replay.sh` using Python 3 and a C++20 compiler.

This is an exact computer-assisted exclusion, not a Lean certificate or a solution of the original problem.
