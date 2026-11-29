# Both common-edge endpoints of overlapping (3,4) type

Consider a robust six-mark no-flow tree in which a common edge has
two endpoint pairs of exterior supports each of sizes three and four
and overlap one. Each pair consists of proper supports with union
all six labels, so neither endpoint has another incident common
edge. Thus the common intersection is the one edge. We exclude
precisely this case, not a case with larger supports or more
vertices in the intersection.

Fix one pair of exterior support masks as 7 and 57 (shared mark
0; labels indexed 0 through 5). Enumerate all 720 relabelings of
the other support pair, quotienting by the stabilizer of the first
unordered pair. This gives the exact 12 possibilities shown in
the log, including equal support patterns. The literal rooted
profile inputs are the same reconstructed four-mark catalogue
already used in the disjoint-small and one-overlap kits. A pure
pair translation period in any actual arm would already solve
the graph by merging its pair and applying the established robust
unconstrained-relative five-mark theorem.

The direct profile compiler normalizes the common stem to 1 and
the exterior stems to 2 and 3. It evaluates the Cartesian product
of the two palette-rotated exterior profiles with XOR at the one
shared label and takes its global palette image swapping 2 and 3.
The full color is encoded in the 1024 points of the first five
loads (the sixth is forced). This is exactly the same overlapping
profile constructor independently checked on 518 complete physical
and cut fixtures in the one-overlap kit.

To avoid scanning whole large Cartesian squares, use exact 3-arm
profiles and replace each literal 4-arm profile by a **subset**
stencil for the first pass, with a paired cut envelope at least
its original upper cut envelope. Of the 9,011 literal 4-arm
profiles, take the 201 inclusion-minimal color sets. Assign
every full profile to the last contained minimum in fixed
size/bitset order. At each paired cut store the Pareto union of
all upper cut possibilities of the full cohort. Thus if a pair
of two lower endpoint color sets intersects, any corresponding
actual pair intersects; and if even the upper caps fail any
robust cut, the actual pair fails it. Independent Python derives
all 9,011 literal memberships and each of the 201 paired
envelopes and checks against the C++ order manifest.

Only if the lower endpoints are disjoint and pass all paired
cuts do we search the exact full cohort products, restoring the
precise physical color mask and original upper cut cap at each
endpoint. Role-side indexing expands every exact pair corresponding
to each lower candidate (if the four-arm is second, it is
the fast-varying product index). There are 121,566 conservative
lower candidates. Their expansion tests 194,693,403 exact
cohort pairs, and 19,556,764 pass the necessary singleton cut
check. Every one has a matching color point; no candidate reaches
the remaining cut checks.

Run the source-only `bash replay.sh` with the adjacent earlier
four-mark certificate shards, or supply their exact joined file.
The computation is exact C++ plus the independent Python cohort
control, not an end-to-end Lean theorem.
