# Excluding support 29 in the order-62, maximum-degree-12 branch

**Theorem.** Let G be a K4-free graph on 62 vertices with maximum degree at most 12. Suppose it contains an edge-minimal subgraph F whose edges cannot be red/blue-colored without a monochromatic triangle, and the nonisolated vertices of F number 29. Then G has a 13-vertex subset containing neither a G-triangle nor an edge of G that is in no G-triangle.

Assume no such free set exists. The [support-29 local reduction](../erdos151-support29-local-sieve/PROOF.md) gives minimum degree eight on the support and total degree surplus 2, 4, or 6 above eight. The [surplus-two theorem](../erdos151-support29-surplus-two/PROOF.md) excludes 2. All excess parts are at most four since F is a subgraph of G. For each of the two remaining sums, list the partitions as multisets of positive excesses; omitting zero parts corresponds precisely to leaving every other active degree equal to eight. Each row is excluded by the cited exact proof, including the unique exceptional degree 12 already ruled out in the local reduction.

| Total excess | Partition | Exceptional F-degrees and exclusion |
|---:|---|---|
| 4 | 4 | [12](../erdos151-support29-local-sieve/PROOF.md) |
| 4 | 3+1 | [11, 9](../erdos151-support29-nine-eleven-pair/PROOF.md) |
| 4 | 2+2 | [10, 10](../erdos151-support29-two-degree-ten-closed/README.md) |
| 4 | 2+1+1 | [10, 9, 9](../erdos151-support29-exception-path-high-high/PROOF.md) |
| 4 | 1+1+1+1 | [9, 9, 9, 9](../erdos151-support29-quartet-all-dense/PROOF.md) |
| 6 | 4+2 | [12, 10](../erdos151-support29-ten-twelve/PROOF.md) |
| 6 | 4+1+1 | [12, 9, 9](../erdos151-support29-excess6-9912/PROOF.md) |
| 6 | 3+3 | [11, 11](../erdos151-support29-eleven-eleven/PROOF.md) |
| 6 | 3+2+1 | [11, 10, 9](../erdos151-support29-excess6-91011-closed/PROOF.md) |
| 6 | 3+1+1+1 | [11, 9, 9, 9](../erdos151-support29-excess6-99911/PROOF.md) |
| 6 | 2+2+2 | [10, 10, 10](../erdos151-support29-excess6-101010-closed/README.md) |
| 6 | 2+2+1+1 | [10, 10, 9, 9](../erdos151-support29-quartet-roster-closed/PROOF.md) |
| 6 | 2+1+1+1+1 | [10, 9, 9, 9, 9](../erdos151-support29-excess6-999910/PROOF.md) |
| 6 | 1+1+1+1+1+1 | [9, 9, 9, 9, 9, 9](../erdos151-support29-excess6-six9-r0/PROOF.md) |

For the four degree-nine exceptions at surplus four, the dense packet explicitly combines with the earlier zero-, one-, and two-edge exceptional subgraphs. For the surplus-six six-degree-nine case, the final packet explicitly combines all four possible counts of degree-nine vertices with two high incidences. The last missing partition was `(2,2,1,1)`, whose 973-word ledger is now complete. Hence all partitions are excluded.

The [support-30 theorem](../erdos151-support30-five-link-types/PROOF.md) and its earlier exclusions left support sizes 21–29 at order 62 in this ambient degree band; the live interval is now 21–28. This assembles exact computer-assisted and analytic ingredients. It does not decide order 62, the full Erdős #151 question, or provide an end-to-end Lean proof.

`node partition-audit.js` regenerates the degree partitions and compares them with the exact dependency ledger. The latter records the Git blob IDs of the proof files in the cited scope, not a claim that the partition audit re-proves those files.
