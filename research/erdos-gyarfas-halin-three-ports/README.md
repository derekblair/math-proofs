# Three-edge cuts with a cubic Halin shore

This packet classifies the exact port-to-port path spectra when one side
is a cubic Halin graph with one vertex deleted. It gives necessary
forbidden intervals on the opposing graph at every dyadic length. For
two such Halin sides, every matching of the ports produces a 4-, 8-, or
16-cycle. The proof is scoped to this cut form and is not a Lean proof
or a proof of the general Erdős–Gyárfás conjecture.

For a bipartite opposing graph in a smallest-order counterexample,
`BIPARTITE.md` proves additional path constraints by constructing
smaller, simple minimum-degree-three graphs. The offset witnesses by
themselves do not force a contradiction: `offset-skeleton.js` gives
weighted subdivision skeletons that satisfy the listed length tests.
The skeletons need not be minimum degree three or minimal
counterexamples, and do not challenge the conjecture.

Run `bash REPLAY.sh` for the literal path/cycle calculation on the five
deletion forms and 150 matched joins, and the separate weighted skeleton
calculation.
