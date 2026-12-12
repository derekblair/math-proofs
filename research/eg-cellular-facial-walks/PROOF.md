# Cellular facial walks: no global simple-face requirement

Let G be a connected finite simple cubic graph cellularly embedded in any connected closed surface Σ. Facial walks need not be simple. Let g be its ordinary girth. Every nonsimple facial walk has length at least 2g. In particular, in ordinary girth at least five, facial walks of lengths five and six are simple automatically.

A facial walk is cyclically nonbacktracking: at each vertex it uses a corner between consecutive incident half-edges, distinct because the vertex degree is three. This is local to a vertex disk, independent of orientability and of repeated vertices elsewhere on the face. If a facial walk of length m repeats a vertex other than its intended terminal repetition, two occurrences split the cyclic walk into two positive-length intervals, both closed walks. In each interval, choose two equal vertices with minimal positive index gap. The enclosed segment has distinct vertices before closure. Its gap is not one (simple graph, no loops), nor two (immediate backtrack at the intermediate index). Thus it is a simple cycle of length at least g. The two disjoint intervals each have length at least g, giving m≥2g. The bundled Init-only Lean module checks this minimal-interval/split theorem with explicit vertex-sequence and girth hypotheses; incidence-to-facial-turn is written.

## Quantitative corollary

If ordinary girth is at least five and there is no C8, the short-face intersection result in the accompanying appendix applies to all 5/6-faces because they are simple. Its proof is local to these two faces, so it never needs any longer facial walk to be simple. The same is true for the opposite-hex and pentagon atlases: in girth at least five they use only the 5/6-facial cycles whose simplicity and proper intersections are now automatic. A tested ring-side neighbor of length four or below is impossible by girth, and length greater than six needs no local closure. Every edge has two sides, interpreted with multiplicity when a long facial walk repeats edges, so Euler's identities and bad-side incidence charging remain exactly valid. Consequently if also no C16,

    n ≤ 56 max(0,−χ(Σ)) + 14 P_dirty + 11 P_clean
      ≤ 56 max(0,−χ(Σ)) + 14 f₅,

where P_clean counts pentagons bordered only by hexagons and P_dirty counts the others. No 3-connectivity, facial simplicity, polyhedrality, orientability or edge-width hypothesis is present. If girth is at least six, the f₅ term vanishes.

## Minimum Euler genus

Define the Euler genus e of a connected graph as the minimum Euler genus of any connected closed surface admitting its embedding, allowing both orientabilities. This minimum is realized by a cellular embedding. For an embedding of a connected graph, take a connected closed regular neighborhood N of the embedded graph and cap each of its b boundary curves by a disk. The graph is a spine of N; its complement in N consists of strips and sectors forming the boundary collars (equivalently use the disk-and-band construction for the graph). Thus adding the caps gives a cellular embedding. If M₁,…,Mᵣ are the closures of the complementary surface components in the original surface, the sum of their boundary counts is b, so r≤b. For each connected compact surface S with k boundary components write e(S) for its Euler genus after capping, and χ(S)=2−e(S)−k. Euler additivity along boundary circles gives

    e(original) = e(N) + Σ_i e(M_i) + 2(b−r) ≥ e(N).

So the capped neighborhood of a minimum embedding has genus exactly e. This argument does not rely on orientability.

In particular a connected finite simple cubic graph of ordinary girth at least six and order n>56 max(0,e−2) has C8 or C16. In ordinary girth at least five a sufficient graph-only condition is n>56 max(0,e−2)+14 c₅(G), where c₅(G) is the number of graph 5-cycles. This follows by applying the more precise embedding bound to a minimum Euler-genus cellular embedding: its 5-faces are simple and no two distinct faces realize the same 5-cycle by the cubic wedge argument (or the automatic intersection lemma).

This is a short-cycle theorem under explicit order/genus/length hypotheses, not a proof of general EG. The appendix reuses the already checked proper-intersection lemma; the two underlying cluster proofs are the frozen opposite-hex and small-face packages. Run lean FaceWalk.lean with ordinary Lean 4.27 to replay actual minimal closed subsegment and split proofs (standard propext, Classical.choice and Quot.sound). No topological argument is claimed Lean-verified.
