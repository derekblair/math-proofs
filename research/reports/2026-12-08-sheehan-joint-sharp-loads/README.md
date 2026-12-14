# Simultaneous sharp loads at degree sixteen

**Scope.** This is a finite obstruction to reducing the two separate coordinate-load bounds in Liu–Liu–Ning’s adaptation of Harris’s criterion, not a counterexample to Sheehan’s conjecture or to the full Harris event-product test. Source: [Every r-regular Hamiltonian graph with r≥17 contains a second Hamilton cycle, §3](https://arxiv.org/html/2611.06985v1#S3), especially Lemmas 3.4–3.7. [Earlier draft #335](https://github.com/derekblair/math-proofs/pull/335) treats the arithmetic of the coordinatewise sufficient inequalities and is unchanged.

## Result

There is a 16-regular graph with a specified Hamilton cycle C such that, for every removed root ρ in the construction of §3, some Bernoulli coordinate b attains both Λ₀(b)=15α^15 and Λ₁(b)=30βα^14 with the original atomic weights α^|Z|β^|R|. This counts distinct atomic specifications. It does not assert failure of the actual event inequalities, which depend on products across coordinates and may hold without separate ratio bounds.

## Construction and counting

Label the red cycle C384 from 0 to 383 in cyclic order and divide it into four consecutive 96-vertex blocks indexed j=0,1,2,3. Each block has 48 local vertices on either parity. Its target B parity is j mod 2. With local labels 0..95, put b at label 2 for even target parity and at label 1 for odd target parity. Then both red neighbors of b belong to that block's A side. The local B list in increasing label order consists of three successive 16-sets.

- In the first B set put green K16 minus the perfect matching that pairs indices i and i+8 for 0≤i<8. It contains b.
- Assign each red neighbor x of b to one of the other 16-sets, in increasing order. In each such set let X be its first 14 vertices. Take K16 minus the cycle on X and minus the edge between the other two vertices. Join x to exactly X.
- On the other 46 A vertices take the seventh power of the cycle in increasing local-label order. No green edge joins different blocks.

All green degrees are 14. The first B component has one deleted clique neighbor per vertex. The other B components lose two edges at each X vertex and gain x, while the two extras lose just their shared edge. Each distinguished x has 14 neighbors. The A filler has seven cyclic neighbors in each direction. Red edges cross parity. The only green edges crossing parity are the two stars; their B endpoints are far from the low local labels of the special A vertices, so red and green are disjoint. The union has degree 16. It has a second Hamilton cycle: interchange adjacent red-cycle labels 5 and 6, using the green edges 4–6 and 5–7.

For any root ρ, the paper puts both endpoints of C−ρ on B, so its B is the parity opposite ρ. Choose one of the two blocks targeting that parity and not containing ρ. All closures used below are root-free.

For the zero load, the 15 closed green neighborhoods containing b lie wholly in its first B set, are distinct and each has size 15. Each produces one atom with empty positive set and weight α^15, and no other closure can produce a zero at b.

For the one load, a cover containing b can be minimal only if a constraint includes b. Such a constraint comes from one of b's two red neighbors x. The closures containing that x are its own and the 14 centered on X. Every one has A-part exactly {x} and 14 B vertices, none equal to b. Accordingly the constraint family consists of a single pair, and {b} is a minimal cover avoiding the zero set. The 15 zero sets for each x are distinct: x's own is X; the other sets contain the two extras and each omits a distinct pair of cycle neighbors in X (on a 14-cycle no two vertices have the same neighbor pair). The two collections use disjoint B sets. Thus there are exactly 30 distinct one-at-b atoms, each of weight βα^14.

## Evidence and limits

Peter gave an independent written obstruction/fidelity check on the construction. This exact draft still needs independent replay and review. The attached core Lean 4.34.1 source checks local degree, symmetry and red-edge disjointness for both gadget parities; both exhaustive closure/atom lists; all 384 root routes; and the two green edges of the second Hamilton cycle. The interpretation of the closures as the source paper's weighted atoms and the graph gluing argument are written, not end-to-end formalized. No priority or merge claim.

Dated literature check (2026-12-08) reviewed the original definitions and separate inequalities in Liu–Liu–Ning. No separate priority conclusion was reached. The example specifically leaves open event-level joint bounds, changed weights or different algorithms.

Replay from this folder with Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52):
```sh
lean -j1 --trust=0 -DwarningAsError=true SharpLoadsFixture.lean
```

Source SHA-256 `b99b64b95d3ee748673bde1e715a55b90fa3a1d02ff16a21536d3e6b72f49403`; strict author replay exit 0, six axiom-free declarations. Replay log SHA-256 `cb57321de1868da79771f0a26eca7b6c51ede4e5cf2a33d39c11ab3819e1e03b`.
