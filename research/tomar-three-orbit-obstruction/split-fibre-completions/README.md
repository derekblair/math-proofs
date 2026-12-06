# Exact split-support completion of three literal Tomar auxiliaries

Retain any one of the three auxiliary resolutions of the public [Problem 8.2 fixture](https://github.com/derekblair/math-proofs/blob/c773579edfc1f1ac98c408111a3f60c095c33abb/research/tomar-8-2-three-line/THREE-WITNESS.json), with its literal triples and its nine literal parallel classes. Allow the **entire underlying STS and base resolution** to vary subject to this retained auxiliary. For each of the three separate choices, no compatible family of four lines containing that literal auxiliary exists. The three families overlap; their sizes must not be added as a count of distinct designs. This is an exact obstruction for those literal auxiliary supports and resolutions, **not** for all split supports, all resolutions with the same cross triples, all STS(27), or order 12 in general.

| Retained auxiliary (zero based) | Cross base resolutions | Labelled STS completions admitting a second line | Live base resolutions | Additional auxiliary resolutions | True triples with retained auxiliary | Quadruples |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 8 | 3 | 50 | 284 | 12 | 0 |
| 1 | 106 | 180 | 1,620 | 2,768 | 96 | 0 |
| 2 | 73 | 4 | 102 | 912 | 12 | 0 |

A *live* base resolution is a base Kirkman resolution admitting a second compatible auxiliary, with no factor for simultaneous global renaming of the 13 base colors. A true triple is counted by its three literal auxiliary class sets and base resolution with one retained line distinguished; all verified triple charts are concurrent. No maximum case among preassigned families of four or seven has been constructed.

## Why the completion families are exhaustive

For each retained auxiliary, the 81 given triples cover every cross pair between three nine-point fibres exactly once, and no within-fibre pair. The complement of their point-pair graph is three copies of K9, explicitly recovered from the omitted triples. Therefore all further triples are within one fibre, and each fibre completes independently to a labelled STS(9). The standalone pair exact-cover enumerator checks that there are 840 such STS(9) on the fixed point labels and each has exactly one parallel resolution of four parallel classes. Thus each of the three retained auxiliary families has 840³ = 592,704,000 possible labelled underlying Steiner systems.

A base resolution preserving the literal auxiliary has its nine cross base roles supported on those 81 triples, necessarily meeting every literal auxiliary class once per role. Independently enumerate every such cross parallel class and every partition of the 81 into them; the counts are 8, 106, and 73. The other four base roles are necessarily internal, with one three-block parallel class of each fibre per role. Choosing the role labels by fibre 0 and then aligning the other two local resolution sets gives 24²=576 choices per STS and per cross resolution. All of these combinations are distinct before one forgets the point labels (counts 2,731,180,032,000; 36,188,135,424,000; and 24,922,017,792,000). No arbitrary choice of mixed base role arrangement is lost: the support of a genuinely retained auxiliary is a union of nine full base colors, with the other four entirely outside it.

## Packet reduction (no scan of the trillion-size products)

A second line omits three cross base colors and one internal color, because it meets the retained line in exactly one color. Its auxiliary class therefore has six cross triples, all disjoint at points, from six distinct cross base colors and six distinct retained-auxiliary classes. These cover six points in each fibre; the three remaining points in each fibre force the internal triple of that class. Thus enumerate every such six-block packet once, assigning its three forced leftovers.

For each cross base resolution and picked six cross colors, partition their 54 triples into nine packets. During the exact cover, reject repeat use of an internal point-pair, even before deciding whether the necessary internal systems can be realized. The nine leftover triples of each fibre must be all but one (three-block) parallel class of its STS(9). Each point occurs in exactly three of them because it was used six times by the covered cross base colors. Their 27 distinct pairs force the remaining triples: the nine uncovered point-pairs must form three disjoint triangles. Complete to all twelve triples, recover its four resolved classes, and record the missing local parallel class. This reconstruction turns each candidate nine-packet cover into at most one underlying STS(27), rather than looping over 840³.

The internal roles must align all three omitted classes, and the three internal blocks within each packet must use distinct remaining roles. For each valid alignment, retain the exact covered auxiliary resolution with its computed four-color omission mask. Group them by actual STS and actual base resolution and compare cross-resolution class intersections. The main implementation checks the joint projective mask geometry by signature matching to literal ordered normalized lines in PG(2,3). The independent implementation finds no four even under the relaxation which only requires pairwise mask intersection one. Every triple counted as true is explicitly assigned a valid projective chart in the independent check. Both algorithms are exact and unbounded: they use different packet enumeration orders and exact-cover pivots, and the independent implementation reconstructs fibres by looking up all distinct nine-triple complements of all 840 STS(9), rather than reconstructing from uncovered triangles. Common terms are Tomar's Definitions 3.2–3.3 in [v1](https://hexagonmath.org/pdf/2611.00389v1).

## Finer controls and scope

- Retained 0: the original underlying STS gives 23 bases, 172 added lines, 12 true triples. The two other labeled systems each change all three fibres and give 16 bases/32 lines and 11 bases/80 lines, neither with a true triple. The first is explicitly isomorphic to AG(3,3), and the second is isomorphic to the original STS but **not** by any isomorphism preserving that literal auxiliary. In particular varying only one fibre nontrivially (839 alternatives in any of three choices) allows no compatible second line. A separate one-fibre restricted algorithm checks all three choices, giving the same original-only result.
- Retained 1: the original gives 60 bases, 178 added lines, 12 true triples. Eighteen systems changing two fibres give 72 bases/72 lines/no triples; 161 changing all three give 1,488 bases/2,518 lines/84 triples. The latter 84 come from seven systems with 12 triples each. Each of these seven underlying systems is isomorphic to the original **by maps preserving the retained literal auxiliary**.
- Retained 2: the original gives 45 bases, 348 added lines, 6 triples. Three systems changing all three fibres give 57 bases/564 lines/6 triples. The one altered system with a triple is likewise isomorphic to the original by a map preserving the retained auxiliary. These comparisons are of the STS with retained auxiliary, not claims that every entire three-line configuration is isomorphic to the original published one. The isomorphism checks are exact because the original has a generating triple; any isomorphism's images on it determine all image points by the unique third point in a pair's block.

`WITNESSES.json` is a derived literal positive control for each of retained 0's three live systems. Standalone `FibreWitnesses.lean` (Lean 4.27.0) verifies those three genuine Steiner/Kirkman/orthogonal-compatible two-line witnesses, including projective labels, with ordinary `decide` and no axioms. It also checks the arithmetic family size for retained 0. The exhaustive classification is cross-checked by two independent exact Python implementations and the completeness proof above, not claimed formalized entirely in Lean.

## Replay

From this directory, run:
```sh
python3 recoordinate.py THREE-WITNESS.json 1 > ROOT1.json
python3 recoordinate.py THREE-WITNESS.json 2 > ROOT2.json
python3 packets.py
for f in THREE-WITNESS.json ROOT1.json ROOT2.json; do
  python3 joint.py "$f"
  python3 independent.py "$f"
done
python3 generate_controls.py
lean FibreWitnesses.lean
python3 isomorphism.py
python3 affine_map.py
```
