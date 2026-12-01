# Lean boundary gluing and a local 16-cycle

The [two-face module](two/FaceGluing.lean) constructs a simple outer cycle in an actual undirected SimpleGraph from the two complementary paths to a shared path. It formally verifies both the exact length identity and the exact mark count.

The [three-face module](three/ThreeFaceGluing.lean) assembles three outer paths and formalizes the particular unmarked-hexagon, unmarked-hexagon, one-marked-nonagon interface. For complementary outer lengths 4, 4, and 7 and one mark, it constructs a 15-vertex core cycle and, with consistent incident port laws, an actual 16-cycle after triangle replacement. It also offers a general list-cycle bridge to the earlier truncation lemma.

The [two-face replay](two/README.md) and [three-face replay](three/README.md) record fresh Lean 4.34.1 module builds and independent import audits against pinned Mathlib with only standard axioms. These are graph-level lemmas **under the stated simple and disjoint path interfaces**. They do not prove an embedding supplies those interfaces, an independent edge-set symmetric-difference formula, or the full restricted or general Erdős–Gyárfás conjecture.
