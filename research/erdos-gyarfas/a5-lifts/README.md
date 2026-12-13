# Dyadic cycles in all regular A₅ lifts of K₃,₃ and Q₃

**Exact result.** Every regular 60-sheeted (A_5) voltage lift of K₃,₃ has a simple cycle of length 4, 8, or 16. For the cube Q₃ the corresponding sharp bound is 32. In the cube, exactly 960 spanning-tree-gauge assignments have no simpler dyadic cycle than 32; they form 16 simultaneous (A_5)-conjugation orbits, and all produce connected covers. Other assignments may produce disconnected covers; none are excluded from the enumeration. Counts are not counts of graph isomorphism classes.

| Base | First length 4 | First length 8 | First length 16 | First length 32 |
| --- | ---: | ---: | ---: | ---: |
| K₃,₃ | 1,838,500 | 10,750,220 | 371,280 | 0 |
| Q₃ | 74,591,105 | 620,120,215 | 82,887,720 | 960 |

## Coverage

Gauge a spanning tree to identity by independent changes of coordinates at each base vertex. Four or five label permutations remain, giving (60^4=12{,}960{,}000) or (60^5=777{,}600{,}000) distinct assignments in the chosen gauge. Simultaneous conjugation of the labels gives isomorphic covers. The main enumerator chooses only a representative from each next-label orbit under the stabilizer of the already chosen prefix, then restricts the stabilizer and multiplies the prefix weight by that orbit size. This traverses each tuple orbit once and the final weight is its orbit size.

Left multiplication by a common group element is a deck automorphism. At least one vertex of any cycle has minimum projected base index; its sheet can be moved to identity and no lower base index appears on the cycle. This justifies the DFS restrictions. Cycle tests track full lifted vertices, not merely base vertices. To check length 32, the enumerator finds two 16-edge paths starting at one vertex and ending at a common vertex with disjoint lifted interiors. Such a pair concatenates to a simple 32-cycle. Conversely a 32-cycle splits into such a pair at its opposite vertex.

The second C++ program generates permutations by cycle-sign parity, uses a different BFS tree and opposite orientations, materializes the lift, and uses the larger (S_5) conjugation action on (A_5) labels. It reproduces the entire raw count through length 16, including the remainder 960 on Q₃. The independent Python checker verifies that the 16 literal residual representatives have distinct size-60 (A_5) orbits, no 4/8/16 cycle, valid explicit 32 cycles, and full generation of (A_5) (connectedness). Together the independent raw remainder and the witnessed distinct orbits account for all survivors.

The exploratory choice of (A_5) came from an interactive Gemini 4 Neon xhigh research exchange. Computation, calibration, and proof of coverage were done independently. This is a finite check of two families, not a Lean proof, a priority claim, or a solution to the full Erdős–Gyárfás conjecture.

## Replay

```sh
bash replay.sh
```

Each numeric enumerator can take about a minute on a fast CPU. The final Python witness-only check takes a few seconds. The script compiles from source, compares both exact histograms, regenerates the 16 walks byte for byte, and reruns the witness check.

Background: [Tucker on permutation-voltage covers](https://www.sciencedirect.com/science/article/pii/0012365X77901315) and [Ducoffe and Dumitru on structured searches for Erdős–Gyárfás counterexamples](https://arxiv.org/abs/2609.28594).
