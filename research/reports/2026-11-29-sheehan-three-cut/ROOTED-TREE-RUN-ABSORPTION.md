# Rooted-tree absorption of omitted runs, with arbitrary spacing

This strengthens the [two-rail ladder](ARBITRARY-RUN-LADDER-ABSORPTION.md): no condition on outside connector lengths, no extra blue anchor-turn edge, and no requirement that the insertion graph be a chain.

## Theorem

Let G be simple quartic, H a Hamilton cycle, and exactly four cycles in F=G−E(H). Fix one complementary component T, with maximal red H-runs forming a collection of disjoint oriented red paths (a singleton has identical start and end). Suppress all runs to distinct labelled red caps; the remaining loopless quartic has three complementary cycles and the reduced red Hamilton cycle.

Suppose the runs admit a rooted tree with the following insertion data. For each directed parent-to-child tree edge, assign a distinct oriented red edge b→c of the parent run and require blue edges b–a_child and d_child–c, where a_child,d_child are that child's first and last vertices. Distinct children of a parent must use distinct insertion edges, but the edges may be adjacent. Assume the root's suppressed red cap is a transition between two remaining blue components. Then G has a second Hamilton cycle.

## Proof

Use the [transition protection theorem](PROTECTED-TRANSITIONS-AND-SUPPRESSION.md) on the reduced quartic to find a different Hamilton cycle retaining the root cap. Its other caps are marked used or omitted. For each used cap, start with its oriented run path. Traverse that path, and at the assigned edge b→c for every omitted child replace b–c by b–a_child, the child's likewise modified red path, and d_child–c. For any child whose own cap was used, do not replace its parent's edge: the child will be expanded independently at its own cap. This nested construction terminates at leaves. It can be reversed as a whole whenever the reduced alternate traverses a cap backwards.

Every omitted run has a unique nearest used ancestor, because the root is used, and is visited once exactly in that ancestor's expanded path. Every used run is visited at its own cap. The replaced edge interiors are disjoint, even for adjacent designated edges, and insertion uses no outside vertex. Hence all replaced cap paths are simple and vertex-disjoint except for their possibly shared outside endpoints, which are already adjacent edges in the reduced Hamilton cycle. Replacement gives a Hamilton cycle on every original vertex. Erasing the visits to T, recording actual labels for virtual-cap traversals, returns the distinct reduced cycle, so the original lift is different from H.

The tree can be an arbitrary path order unrelated to the order the runs appear on H. In that special case each insertion substitutes one red turn for a forward left rail, the farthest omitted run's turn, and backward right rails. This directly traverses the anchor's own left and right rails and needs neither a blue anchor turn nor any exterior shortcut. Single-vertex child runs work as leaves; in the path-order case a retained run with an omitted child simply needs one red insertion edge, allowing length-two runs with single-vertex rails.

Nested suppressions still compose when the previous required cap is a never-replaced red edge of a later run (not one of its assigned insertion edges). Every lift preserves those red edges of every run regardless of omitted/used status, so restoring any later component also restores that preceding mark. Conditional over the geometry, this can involve an arbitrarily large number of blue components.

## Exact independent fixtures

[Separated singleton-rail replay](separated-singleton-rails-replay.js) uses a 32-vertex 4-connected simple quartic with seven red runs of two vertices, at least two exterior vertices separating consecutive runs, and no prescribed blue anchor turns. It checks all 4,960 triple vertex deletions and all 2,054 reduced Hamilton cycles through the root cap. A witness omits all six other caps, and 1,028 reduced cycles have several omitted blocks.

[Branching-tree replay](rooted-run-insertion-replay.js) uses a 46-vertex 4-connected simple quartic with seven four-vertex runs organized into a binary insertion tree. The replay completes the required blue edges to one cycle via a fixed seeded search, checks all 15,180 triple vertex deletions, and lifts all 2,054 reduced cycles through the root cap. In 58 of them the entire six-run descendant forest is omitted; in 413 both root children must be inserted. Every lift is checked on actual edge identities and full vertex coverage.

This is an unbounded geometric subclass of four complementary components, including 4-connected hosts, not a proof for every such host. No Lean or priority claim.
