# Canonical four-cut partitions give a conditional 508-vertex kernel

The earlier robust six-mark zero-flow reduction leaves a physical
cubic tree with 2–10 mixed cherries of distinct label pairs and no
monochromatic cherries. We keep its minimal selected shaft-pendant
certificate with at most 70 protected positions and the earlier
length-six/three-anchor shortening rules. This note sharpens the
564 physical cutoff to 508. It does not prove existence,
nonexistence, or an exhaustive search through the cutoff.

Fix a terminal t and consider only u with t–u minimum cut four.
Write C_u for the least t-side of such a cut (the intersection
of every minimum t-side for that ordered pair, still a minimum cut
by submodularity). If v lies outside C_u, the cut C_u is feasible
for t–v, and that pair also has minimum four by robustness. Thus
C_v is contained in C_u. Since u is outside C_u, it is also
outside C_v; as C_v is now feasible for t–u, C_u is contained in
C_v. In particular C_u=C_v. Different canonical four-cuts for
t therefore have disjoint sets of opposite-side mark labels
(if they shared one label w, both would coincide with C_w).
These sets partition the other marks whose cut value to t is
four. Add singleton blocks for any unused marks to get an
ordinary partition of all five labels other than t.

Let H be the simple graph on the six marks whose edges are
the mixed cherries, with m edges. Let d(t) be its degree at t,
and c(t) the number of chosen optional shaft pendants at t in
the minimal cut certificate. Each chosen pendant crosses some
canonical four-cut (the previously proved edge deletion and
intersection charging argument). If c(t)+d(t)>4, every charging
cut contains an interior tree edge: otherwise all physical
interior vertices lie opposite t and all t-adjacent chosen and
cherry pendant edges cross. Every signature edge of H across
the mark partition also forces a distinct mandatory cherry
pendant crossing, separate from the interior and chosen edges.
So a canonical charging cut whose mark set opposite t is P
charges at most max(0, 3−|δ_H(P)|) chosen t-pendants. For a cut
that charges none we count zero. This proof needs neither
edge-disjoint charging sets nor a canonical cut for every mark.

Therefore
    c(t) ≤ max(4−d(t), max_partition Σ_P max(0,3−|δ_H(P)|)).
The internal maximum is over the 52 partitions of the other
five labels. Adding necessary unused singleton blocks in the
actual partition cannot reduce this nonnegative sum. For
d(t)>4 the second term provides a nonnegative bound. Summing
this over the six marks and capping the sum at 70 gives B.
This proof differs from the previous pairwise bound (and its
triple-sharing refinements) by never counting one canonical
cut multiple times for its different opposite-side terminals.

As before the number of shafts is s=2m−3 and there are 2m−2
junctions. Our three-anchor shortening gives total shaft
positions at most 6 floor(B/4)+2B+9s. Enumerate all 30,811
labeled simple H with 2–10 edges; both the explicit partition
enumerator and the subset maximum dynamic program regenerate
the same per-graph B and cutoff. The table's largest cap is
**508 vertices**, for m=2. If there are at least three cherries
the same table yields **488 vertices** at worst. For m=10 it
gives 468. The table allows graph signatures even if no physical
tree obstruction with that signature exists.

Run `LEAN=/path/to/lean bash replay.sh`. Ordinary Lean verifies
the abstract mutual containment of canonical sides and their
opposite disjointness under minimality, plus the numerical
maximum. The independent per-signature enumerators are not a
Lean theorem; the overall physical reduction is a written proof
using the previous source-backed reductions.
