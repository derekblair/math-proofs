# Order-79 pure no-clean core: no ordinary type-two or type-three lines

For the order-79 reduction, the pure core with (p,q,e)=(37,33,99) and line roster (9,24,0,0) is excluded under the target girth and C16 restrictions. The exact search uses a cubic 001 root; PROOF.md in the archive derives existence of such a root, rules out full outside lines, and constructs all four possible shapes of the one exceptional outside line.

The two halves of B and the AB-inactive half of A have pairwise disjoint outside-line families, each with demand six or seven. Their sum is 18 or 19. Demand 19 is eliminated by the separate saturated source archive (all 12 templates). Demand 18 gives one exceptional line, with 23 feasible modes and one arithmetically impossible mode. All 23 terminate with no witness or cap. The last uses first-use rooted-tree symmetry that fixes every existing assignment. The terminal ledger counts 421,881 skeletons and 91,239,040 nodes. Five relaxed controls are verified separately. The capped exploratory attempt is not part of the evidence.

- Unsaturated source SHA-256: `553dbb896c054bc1a5aaa0ffa1d523ae4a98b6cb2fee9313dfafcc4634a4a4ae`; unpack and run `sh replay.sh`.
- Saturated source SHA-256: `52c8e214321fbe4a2ee00543874f89c5e2ca8d72467d043d7c31ec138008c1a6`; unpack separately and run `bash replay.sh`, or `RAW_REPLAY=1 bash replay.sh` for recompilation and full replay.

This is a computer-assisted exclusion of one line roster only. Other pure and nonpure no-clean cores and clean order-79 cases are not resolved by this packet. It is not a Lean proof and makes no claim about unrestricted Erdős–Gyárfás.
