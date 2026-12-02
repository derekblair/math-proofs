# All abelian covers of the four-cell ladder and every prism

The literal lattice collision certificate for the path ladder P5 square K2 proves that every abelian voltage cover, over any abelian group, has a simple cycle of length 4, 8, 16, or 32. It uses 79 reachable strict lattice states (27, 21, 24, and 7 at the four lengths) and 732 same-base collision pairs. The verifier is exactly the independent BigInt-minors program in verify.js, with a separate JSON fixture. The invariant and strict-inclusion termination are detailed in proof.md.

A cover of a graph G restricts to a cover of any subgraph F by retaining just the fibers and the edges above F. No vertices are identified by this restriction; consequently a simple cycle in this restricted cover is also simple in the full graph. For n≥5, the prism C_n square K2 contains P5 square K2 as a literal subgraph: take five consecutive columns and omit the rim-wrap edges if n=5. Thus all abelian covers of these prisms contain one of 4, 8, 16, 32. The triangular prism n=3 and cube n=4 are independently certified in the six-base data, with upper bound 16. The theorem therefore applies to all n≥3 and to any graph containing a four-cell ladder. It does not apply to arbitrary cubic bases.

The root fixture for the ladder has least dyadic length 32 in the maximal abelian cover: the exact independent reversed-tree search found no smaller lengths in 84,764 prefixes, and the literal root walk survives the finite connected (Z/33)^4 quotient. This certifies sharpness for the ladder itself. The optional prism-family lower bound is separate and not needed for the universal upper theorem.

Replay: `node verify.js ladder-P5.json`. See `replay.json` for exact audit counts. The result is computer-assisted and has not been checked in Lean.
