# A support-29 minimal core needs at least three exceptional vertices

In the order-62 K4-free branch of Erdős #151, assume maximum ambient degree at most twelve and no ambient-free 13-set. Let a selected edge-minimal triangle-Ramsey core have 29 active vertices. Then at least three of them must have core degree greater than eight.

This is a summary consequence of the exact individual proofs in this branch. The [support-29 sieve](../erdos151-support29-local-sieve/PROOF.md), together with the [surplus-two exclusion](../erdos151-support29-surplus-two/PROOF.md), leaves only total surplus four or six over the lower bound eight on active core degrees. The unique-exception case of the sieve either could not survive or already falls into the excluded surplus-two case; each exceptional degree is at most twelve. Hence a single exception of surplus four or six cannot occur.

With two exceptions the possible positive excess pairs are exactly:
 
- Surplus four: (1,3) or (2,2). The [degree-nine/degree-eleven proof](../erdos151-support29-nine-eleven-pair/PROOF.md) and [two degree-ten proof](../erdos151-support29-two-degree-ten-closed/README.md) exclude them.
- Surplus six: (2,4) or (3,3). The [degree-ten/degree-twelve proof](../erdos151-support29-ten-twelve/PROOF.md) and [two degree-eleven proof](../erdos151-support29-eleven-eleven/PROOF.md) exclude them.

Thus a support-29 core in this exact setup, if any, has at least three exceptional vertices. The remaining positive excess profiles are contained in
```
A=4: (1,1,2), (1,1,1,1).
A=6: (1,1,4), (1,2,3), (2,2,2), (1,1,1,3), (1,1,2,2),
     (1,1,1,1,2), (1,1,1,1,1,1).
```
This does not assert realizability of any listed profile. Nor does it close smaller support at order 62, order 61, or the full conjecture. The proofs combine written graph lemmas and exact finite replays, not an end-to-end Lean verification.
