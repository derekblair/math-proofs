# Compressed jump-number algorithms for chain substitutions

Input: a finite quotient poset together with positive binary-encoded chain lengths. Each quotient vertex is replaced by a chain, with all cross-chain comparabilities specified by the quotient. The expanded poset can be exponentially larger than the input.

- [Maximum and succinct witnesses](jump-compressed-greedlex.md): batch the published GreedLex rule to compute the exact maximum and a compact maximizing extension; the companion interpolation replay produces compact exact-target extensions above a given lower witness.
- [Endpoint formulas](jump-compressed-endpoints.md), [interval endpoints](jump-compressed-interval-endpoint.md), and [fixed-dimensional maxima](jump-compressed-maximum-fixed-dimension.md) give alternate proofs and algorithms.
- [Minimum at bounded Hasse treewidth](jump-hasse-treewidth-minimum.md) gives a separate exact algorithm on a supplied bounded-width decomposition. This is not a polynomial-time algorithm for unrestricted quotient minimum.

Run the JavaScript files with Node.js; the Lean companion checks a supporting identity, not the entire algorithm. The report discusses the relevant GreedLex and graph-theoretic prior work; no priority claim.
