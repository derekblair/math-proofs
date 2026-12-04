# Clean-hexagon exclusion for order-63 three-port bipartite arms

A simple bipartite graph on 63 vertices with three degree-two ports all in one part and all other vertices cubic cannot contain a clean hexagon while avoiding cycles of lengths 4, 8, and 16. Clean means neither the hexagon nor its first shell meets a port. This is a finite computer-assisted exclusion of the clean-hexagon case **only**. Graphs without any clean hexagon are outside this packet; it does not rule out all order-63 arms or raise the scoped separator bound beyond 206. It is not a Lean proof.

## Exact normalized configurations

The side sizes are 32 and 31. Use the previously checked [clean-hexagon geometry](../erdos-gyarfas-three-port-order59/PROOF.md). Without an ear there are 12 vertices per side through L2, L3 sizes 12−e and 12−e−t, exterior sizes e+8 and e+t+7, and 20 plus suffix labels. Here e is the horizontal matching size and t is the number of plus ports on L2. The exact prefix-normalized roster contains 15,035 representatives. In the special 020202 mode, the literal orbit control checks the 24 maps and covers all 2,600 raw port placements, giving 7,13,10,3 representatives by t after symmetry and exterior-label normalization.

With an ear, there are 11 vertices per side through L2, L3 sizes 10−e and 10−e−t, exterior sizes e+11 and e+t+10, and 21 plus suffix labels. The literal port-orbit roster contains 558 representatives. In either case allowing all compatible opposite-part suffix edges enlarges the search; it never excludes a genuine completion solely on the basis of level names.

## Search, exact transfer, and result

Use the bidirectional suffix proof and independent small residual controls from the [order-61 packet](../erdos-gyarfas-order61-three-port-complete/PROOF.md). Branch on the full remaining neighborhood of a constrained vertex on either side; exact degree deficits, no duplicate edges, and old simple paths of lengths 3, 7 and 15 enforce all restrictions. Apply first-use ordering only among genuinely interchangeable untouched exterior vertices with the same port status. The root checks reproduce the 38 independent literal residual fixtures, including both positive and negative pooled cases. All successful runs check for a witness, and caps are never considered exclusions.

The no-ear lane disables port transfer, and exhausts all 15,035 seeds in 908 exact shards: 5,027 fixed-prefix rejections, 7,334,803 nodes and 400,680,681 path checks. It thus supplies an independent transfer base. In the ear lane, 254 audited static transfers strictly decrease the number t of L2 ports. The dynamic transfer uses the same saturated-cycle and conservative possible-shell-adjacency rule as at order 61. A dynamic transfer leads to the already closed no-ear case or a strictly smaller t in the ear case. By induction in t, the 304 additional exact bidirectional searches close all 558 ear representatives, with 473,492 nodes, no witness, and no cap.

Run `sh replay63.sh` with Python, Node and C++20. It regenerates the orbit lists, literally tests the checker, and exactly compares each recorded shard and all coverage totals. It does not address the separate no-clean-hexagon branch.
