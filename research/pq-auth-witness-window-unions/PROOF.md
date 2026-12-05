# Fixed witnesses after arbitrarily many interval exposures

Keep the ideal fixed-witness model and allowed-pair path from the [single-window result](../pq-auth-witness-coloring/PROOF.md). The raw history may now expose the union of any family of length-w windows on the n-slot path, where 1 ≤ w < n. Allowed pair replies are between consecutive still-live slots. Take the no-raw history as legal; repeated windows do not change the exposure. Then the **exact** minimum number of fixed support witnesses is

`1 + 2(n-w) + max(n-2w,0)(max(n-2w,0)+1)/2`.

The number is quadratic in n for fixed w, unlike the n-w+2 single-window bound with a no-raw history. No production cryptographic security or performance claim follows.

## Proof

A nonempty live component is an interval I=[a,b]. If a>1, slot a-1 is exposed by some window avoiding I. That window lies to the left, so a-1≥w. Similarly if b<n then n-b≥w. Conversely, for any interval satisfying these conditions, the entire prefix [1,a-1] is the union of windows wholly contained in that prefix (if nonempty), and the entire suffix [b+1,n] is likewise a union. Taking them together exposes exactly the complement of I. This includes I=[1,n] via the empty union.

The fixed-witness criterion requires C⊆H⊆L for each live set L and each connected component C of L. For the particular history with L=I the unique component is I, so H=I is forced. Every possible component is therefore mandatory. Conversely taking all of them is sufficient, since for arbitrary L each of its components can use itself. The total is one full path, n-w proper prefixes, n-w proper suffixes, and all nonempty intervals inside [w+1,n-w], giving the claimed result. If the no-raw history is explicitly omitted, remove exactly one witness.

More generally, for an arbitrary graph and raw histories closed under union, define R(C) as the union of all permitted exposures disjoint from a realizable live component C. The complement of R(C) is a legal smallest live set containing C, and C stays a component. The criterion therefore needs to be checked just once per distinct realizable component C against that smallest live set. In particular if R(C)=V minus C then C forces its own witness; this is the property used here. Closure under union is essential to this argument; do not apply it to a history restricted to one exposure or a fixed smaller exposure budget.

## A budget of just two raw windows

Take the same path and allow at most two exposures. For an interior live component I=[a,b] (a>1,b<n), both adjacent slots are exposed. The only way to do this with two windows disjoint from I is to use precisely [a-w,a-1] and [b+1,b+w]. Consequently there is exactly one demand for each possible interior interval. Those intervals range over the M=max(n-2w,0) central slots. Two distinct overlapping intervals conflict, since an endpoint difference puts an exposed neighbor of one into the other. Two disjoint intervals I,J with I to the left of J conflict just when the gap between them contains fewer than w slots: the left point of J then meets the right exposure of I, and vice versa. Thus the interior-demand conflict graph is exactly the intersection graph of the closed intervals [a,b+w].

Let Q be the maximum number of these enlarged intervals containing one point, with Q=0 if M=0. Q is the exact optimum for interior demands alone: a point of depth Q forces Q distinct supports, while processing enlarged intervals by left endpoint and reusing a color only when its last right endpoint is strictly before the next left endpoint uses no more than Q colors. The supports themselves are unions of original component intervals within each color, by the fixed-witness criterion. Integer endpoints suffice to test Q. With the interior coordinates shifted to 1 through M, depth at integer x is

`sum(max(0, M - max(a, x-w) + 1) for a in 1..min(M,x))`.

The whole-path, prefix and suffix demands can each be covered by the component itself, one per distinct component even when more than one history realizes it. The full optimum is therefore between Q and Q+2(n-w)+1, independent of any interactions between the two classes. For fixed w, Q=n²/4+O_w(n): intervals covering a central point give the lower bound, and for 1≤x≤M the sum is at most x(M-x+w+1); the w remaining integer endpoints have depth at most Mw. Hence even a budget of **two** windows forces quadratic witness count, with leading coefficient 1/4. In comparison a single window uses n-w+2, and unrestricted window unions have leading coefficient 1/2. No formula for the exact global two-window optimum is asserted.

## Replay

Run `python3 control.py`. It exhausts every window subset for n through 12, asserts both the exact interval roster and that every one occurs as the only nonempty live component, tests omission of the empty history, and checks the arbitrary-graph maximal-avoidance observation over all labelled graphs on up to four vertices and several union-closed raw families. It also exhausts both-window histories through width 12, verifies the expanded interval conflict equivalence pair by pair, and tight-checks independent greedy interval coloring against direct depth. These are exact finite controls, not a Lean formalization. This is a mathematical consequence within the ideal reduction, not a new KEM or attack workflow.
