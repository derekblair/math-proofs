# Four public seeds: no improvement within ten deletions

All four explicitly cited 682-edge odd-square edge sets of the Minamoto
paper are local optima against **any** edge additions accompanied by at
most ten deletions. The same check through eight deletions succeeds
on all 49 seeds in their four connected zero-energy single-vertex
gauge components. These are local exclusions, not a statement about
all odd-square optima or the unrestricted 683 candidate. No Lean
formalization or independent review.

## Replay

Run within this directory:

    python pack_radius.py > ALL4.in
    g++ -O3 -std=c++20 radius_partial.cpp -o radius
    for r in 7 8 9; do echo "radius $r"; ./radius "$r" < ALL4.in; done
    python gauge_components.py
    ./radius 10 < ALL4.in
    ./radius 8 < GAUGE.in

The four seeds read by pack_radius.py are validated on all 1,792
squares. The component search ends with four pairwise disjoint
components of sizes 13, 6, 11, 19. It tests every degree-four vertex
at each encountered state; vertex flips preserve odd-square parity
and the size exactly if and only if the current degree is four.
Explicit literal square checks run for every new state, and GAUGE.in
contains the 45 extra labelled states in deterministic order.
PARTIAL.log, RADIUS10.log, GAUGE-7.log and GAUGE-8.log contain the complete negative outputs.
The two additional input arrays come from the positive_edges fields
of q8_B_witnesses.json in Minamoto's MIT-licensed repository (upstream
Git blob 8376c92039711900aad78de1e58c613b15aace0c).
They are attributed, not new witnesses. THIRD-PARTY-LICENSE applies.

## Search proof

Use the blocking-square relaxation defined in README.md. A branch
chooses an absent edge that is not yet enabled, then hits one seed
edge in each currently unhit blocking triple. Those triples are
pairwise disjoint because two squares incident to the same cube edge
intersect only in that edge. Thus the remaining demand of an addition
is exactly the number of still-unhit blocking triples, and choosing
one from each gives all inclusion-minimal completions for that
particular addition. The DFS proof in README.md applies; a bound
discarding any partial branch need only prove that no completion
of the branch would be profitable.

At current removal count k, suppose h additions are already enabled.
A strict increase after j more deletions needs at least k+j+1-h
further additions. Such candidates must have demands in [1,j].
Two optimistic tests can rule out all continuations:

1. Count enabled additions and all still-viable additions up to
   remaining radius. If there are at most k+1 of them, no proper
   extension can improve; if none remain viable, stop as well.
   The same test can be applied *inside* a triple-choice product,
   even when the edge chosen for activation is not fully enabled.
2. For each admissible j, sum the k+j+1-h smallest demands among
   additions with demand at most j. This is a lower bound on the
   number of required blocker incidences. For every unremoved seed
   edge count its incidences with still-unhit triples of those
   viable additions. The sum of the j largest counts is an upper
   bound on the coverable incidences (it even counts duplicate
   hits in a triple multiple times). If the lower bound exceeds
   that upper bound for every j, prune. An edge is incident to at
   most seven such triples, one for each square that contains it.

The remaining deficit histogram is exactly updated on every edge
insertion and restoration via inverse triple incidence. A removal set
is memoized by its sorted ten-bit edge indexes and four-bit size, so
memoization has no lossy compression. Hash collisions are handled by
ordinary key comparison. Only memoizing expanded states still gives
the same mathematical coverage.

Additional run controls: radius_fast.cpp uses neither the incidence
bound nor the intermediate product bound. It completed radius eight
on all four original seeds, with 1,130,155,477 search calls total
(see FAST-RADIUS8.log), independently reproducing all four negatives
without the new pruning rules. Both previous two-seed Python radius-six
negatives and 512 literal smaller controls are retained as well.
