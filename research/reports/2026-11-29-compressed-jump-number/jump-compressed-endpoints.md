# Exact jump support for binary-encoded chain substitutions

Let Q be a q-element poset. Replace each type i with a chain of positive length L_i written in binary, preserving all quotient relations between distinct types. Let N be the sum of the lengths. Compute the entire support of the jump-count distribution as two endpoints in O(q² 2^q log(N+1)) bit time with basic bigint arithmetic and standard adjacency lists. Then an arbitrary target query takes a comparison with each endpoint. There is no expansion of the input.

The earlier phase, flow and fixed-dimension ILP algorithm gives q^{O(q)} poly(input size) bit time for exact feasibility and constructs a succinct witness. This endpoint calculation removes the integer program for support and computes the maximum. Its proof uses the previously established interval theorem. It yields neither the integer multiplicities nor a succinct witness for an arbitrary target. For those tasks see jump-binary-chain-queries.md and jump-binary-chain-succinct-witness.md.

## Minimum

Deleting a label from a linear extension never increases the number of jumps. If both incident adjacencies were bumps, transitivity makes the new adjacency a bump. If at least one incident adjacency was a jump, the new adjacency can contribute at most one jump. Endpoints are immediate. Choose one representative per chain, and delete every other label. The result is a quotient extension and has no more jumps than the original. Conversely, fully expanding each type in any quotient extension keeps the jump count. Thus the lower endpoint is exactly the ordinary minimum jump count on Q. An ideals and last-label DP costs O(q² 2^q) primitive operations. An explicit quotient optimum also describes a succinct lower-end witness.

## Maximum

Write H for the incomparability graph of Q. The incomparability graph G of the inflated poset is obtained from H by replacing each vertex i with an independent set of L_i identical neighbors outside the set and joining type pairs precisely when their quotient types are adjacent. Let π(G) be the minimum number of vertex-disjoint paths partitioning G, counting singletons as paths. Theorems 2 and 8 of Deogun, Kratsch and Steiner give π(G)=1+min bumps=max(1,scattering(G)) for cocomparability graphs. Their scattering definition excludes cuts leaving exactly one connected component. Including those cuts does not change the maximum with 1 because c(G−S)−|S|≤1 there. The very small graph cases satisfy the identity directly. Thus maximum jumps are N−π(G). [Deogun, Kratsch and Steiner, 1997, Theorems 2 and 8](https://www.sciencedirect.com/science/article/pii/0012365X95003595)

For a cut S in G let A be the types having a surviving label. Every connected component of H[A] with two or more types induces a single connected component in G−S. A type with a surviving neighbor is connected to that neighbor through complete bipartite edges, so every copy lies in the same component along quotient paths. Every isolated type instead contributes one singleton per surviving copy. For any fixed A, retaining all copies of each type in A weakly increases the number of components and decreases |S|. Therefore a maximizing cut may be taken as a union of full deleted types.

For A a subset of the quotient, let h(A) count the connected components of H[A] with at least two types and I(A) be the isolated types in H[A]. The closed formula is

    π(G) = max(1, max over A of [ h(A) + ∑(i in I(A)) L_i − ∑(i outside A) L_i ]).

Scan the 2^q subsets and evaluate each expression by a graph traversal, without materializing G. Each value uses O(log(N+1)) bits. Working with a q by q adjacency matrix gives the stated time even when q exceeds a machine word. A subset attaining a value greater than 1 is a short cut certificate for the resulting upper bound on jumps.

## Decision queries and validation

The interval theorem states that every integer between the minimum and maximum jumps is attainable. Use jump-spectrum-exact-delay.md for the earlier proof, and jump-linear-interpolation.md for a faster construction on explicit endpoint extensions. For the binary input, caching the two integers reduces later queries to two bigint comparisons. The compressed target-witness construction and the modular counting problem remain separate.

The replay independently computed both extrema on the fully inflated posets using an ideals DP. It matched the compressed formula on 4,500 seeded arbitrary quotient and length instances and three unexpanded 100-digit fixtures. The finite test does not establish the cited graph theorem. jump-compressed-endpoints-replay.js
