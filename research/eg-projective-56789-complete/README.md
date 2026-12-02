# Power-of-two cycles for all partially truncated projective cores with face sizes 5–9

**Theorem.** Let G be a finite simple connected cubic graph with a polyhedral cellular embedding in the real projective plane. Suppose that each face boundary has length 5, 6, 7, 8, or 9. Replace any subset of vertices of G by triangles, attaching their three incident edges bijectively to the three triangle vertices. The resulting graph has a simple cycle of length 8, 16, or 32. There is no width, cyclic spacing, neighbor quota, or mark placement condition.

This is a written proof with exact finite local checks. It covers the entire stated family, not every projective cubic graph, not the full Erdős–Gyárfás conjecture, and not an end-to-end Lean proof. Its separate Lean components certify exposed patch gluing, the induced face-path perimeter, exact marks, and actual lifted cycles for specific structures. The completeness of the local finite enumerators is proved in writing, not in Lean. No literature priority claim.

## Proof assembly

Assume none of 8, 16, 32 occurs after the truncation, and call a vertex marked when it was replaced. Scale notation: P,H,B,O,N are faces of sizes 5–9; a suffix gives the number of marked vertices. A larger neighbor of a nonagon has size at least seven. A lower smaller neighbor is P0, P1 or H0. The established mark palette and the absence of mixed smaller neighborhoods are in the pinned [quota-four and no-mixed packets](../eg-projective-56789-all-quota-four-and-no-mixed/PROOF.md).

1. The independent [short-bridge reduction and exclusion](../eg-projective-56789-short-b0-bridges/README.md) implies that some nonagon must have a lower smaller neighbor and at least five larger neighbors. It does not impose a quota on high or all-large nonagons.
2. Such a nonagon can only be N0 or N1 by the pair palette. The [P1 contact exclusion](../eg-projective-56789-no-lower-n1-p1/PROOF.md) handles N1 beside P1. The [two-sided lower N1 proof](lower-n1/PROOF.md) excludes P0 contacts and makes every H0 contact force another H0 two seats farther around the same nine-link. Iterating addition of two around nine seats contradicts the singleton requirement. Thus there is no lower N1 anywhere.
3. The [exact lower N0 check](lower-n0/PROOF.md) exhausts q=5,6,7,8 larger neighbors with at least one lower smaller neighbor. It returns zero terminal patches in every quota. This contradicts step 1.

The separate paper [Power-of-two cycles in projective cubic graphs of large edge-width](https://arxiv.org/abs/2610.26403) assumes large edge-width and obtains a contractible power-of-two cycle. The stated result above instead bounds core face sizes, does not bound width, and obtains one of three exact lengths, without asserting contractibility. These scope differences do not establish literature priority.

## Replay

Verify `sha256sum -c SOURCE.sha256`. For N1 use `sh lower-n1/check.sh` with a standard C compiler and Python 3 (compiles the exact cycle predicate from source); compare with `lower-n1/REPLAY.log`. For N0 use `sh lower-n0/replay.sh` with Python 3 (matches the four complete logs and singleton control). Use the linked sibling packets for the no-mixed and bridge upstream stages. No generated binary is shipped. The current C/native predicate has independent exact Python controls; this is not a native Lean tactic.
