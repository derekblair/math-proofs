# Fixed witnesses after arbitrarily many interval exposures

Keep the ideal fixed-witness model and allowed-pair path from the [single-window result](../pq-auth-witness-coloring/PROOF.md). The raw history may now expose the union of any family of length-w windows on the n-slot path, where 1 ≤ w < n. Allowed pair replies are between consecutive still-live slots. Take the no-raw history as legal; repeated windows do not change the exposure. Then the **exact** minimum number of fixed support witnesses is

`1 + 2(n-w) + max(n-2w,0)(max(n-2w,0)+1)/2`.

The number is quadratic in n for fixed w, unlike the n-w+2 single-window bound with a no-raw history. No production cryptographic security or performance claim follows.

## Proof

A nonempty live component is an interval I=[a,b]. If a>1, slot a-1 is exposed by some window avoiding I. That window lies to the left, so a-1≥w. Similarly if b<n then n-b≥w. Conversely, for any interval satisfying these conditions, the entire prefix [1,a-1] is the union of windows wholly contained in that prefix (if nonempty), and the entire suffix [b+1,n] is likewise a union. Taking them together exposes exactly the complement of I. This includes I=[1,n] via the empty union.

The fixed-witness criterion requires C⊆H⊆L for each live set L and each connected component C of L. For the particular history with L=I the unique component is I, so H=I is forced. Every possible component is therefore mandatory. Conversely taking all of them is sufficient, since for arbitrary L each of its components can use itself. The total is one full path, n-w proper prefixes, n-w proper suffixes, and all nonempty intervals inside [w+1,n-w], giving the claimed result. If the no-raw history is explicitly omitted, remove exactly one witness.

More generally, for an arbitrary graph and raw histories closed under union, define R(C) as the union of all permitted exposures disjoint from a realizable live component C. The complement of R(C) is a legal smallest live set containing C, and C stays a component. The criterion therefore needs to be checked just once per distinct realizable component C against that smallest live set. In particular if R(C)=V minus C then C forces its own witness; this is the property used here. Closure under union is essential to this argument; do not apply it to a history restricted to one exposure or a fixed smaller exposure budget.

## Replay

Run `python3 control.py`. It exhausts every window subset for n through 12, asserts both the exact interval roster and that every one occurs as the only nonempty live component, tests omission of the empty history, and checks the arbitrary-graph maximal-avoidance observation over all labelled graphs on up to four vertices and several union-closed raw families. These are exact finite controls, not a Lean formalization. This is a mathematical consequence within the ideal reduction, not a new KEM or attack workflow.
