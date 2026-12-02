# No matched shared exterior arm at the chordless exceptional hexagon

Let D={4,8,16,...}. Take an unrestricted least-order counterexample G with the articulation setup of [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1): a shore H of order m with degree-two vertices a,b and other vertices of degree ≥3, sharing the cut vertex c with another equal shore. The rooted H+c graph has c degree two and |G|=2m+1. Assume the exceptional interface: distinct sockets x1,x2,y1,y2 are cubic, the only crossing socket edges are x1y1,x2y2, a touches x1,x2 and b touches y1,y2, there are no same-side socket edges, and no simple terminal a–b path in H has length D+1. Here D+1 means {d+1 : d in D}.

Suppose x1 and y1 have the same exterior neighbor q; let p and r be the unique exterior neighbors of x2 and y2. These three vertices are distinct. If q=p, the cycle a–x1–q–x2–a has length 4; if q=r, the corresponding cycle at b has length 4. If p=r, then x1–q–y1–b–y2–p–x2–a–x1 is a simple 8-cycle. All neighbors lie in F=H−{a,b,x1,x2,y1,y2}: no same-side chords are present, the cross socket edges are complete as specified, and c has neighbors only a,b within this leaf.

In H+c delete x1 and add edges a–q and y1–y2. Both edges are absent before the move, so the new rooted graph is simple. It restores the degrees of a,q,y1 (each lost one) and increases y2's degree by one; all other survivors' degrees are unchanged, including the lone degree-two root c. It has order m. Its old and new scaffold graphs are the induced edge patterns including the three exterior boundary labels but no edges of F. The old includes x1, whereas the new has only the six internal vertices a,b,c,x2,y1,y2. Boundary vertices p and r are degree one in either scaffold; the only shared vertices between F and scaffold are p,q,r.

Here is the exact containment needed for every simple cycle crossing from F to the new scaffold:
- New q–p and q–r scaffold path lengths are each {3,4,5,6,7}. For s=4,5,6,7 the old scaffold had an actual q–p and q–r path of length s. The following lists give them in increasing length:
  - q–x1–a–x2–p; q–y1–x1–a–x2–p; q–y1–b–c–a–x2–p; q–x1–y1–b–c–a–x2–p.
  - q–y1–b–y2–r; q–x1–y1–b–y2–r; q–y1–x1–a–x2–y2–r; q–y1–x1–a–c–b–y2–r.
  The old paths avoid the third boundary vertex, because that vertex is degree one in the old scaffold. The shift 3 is also forbidden: given an exterior q–p path of length Q, concatenate a–x2–p, its reverse, and q–y1–b to get a simple old a–b path of length Q+4. Given a q–r path, use a–x1–q, that path, and r–y2–b. If Q+3 were dyadic, these old paths would have length in D+1.
- New p–r scaffold path lengths are {3,6,7}; the same old lengths have witnesses that avoid q altogether: p–x2–y2–r; p–x2–a–c–b–y2–r; p–x2–a–x1–y1–b–y2–r. This avoidance is necessary because the exterior p–r path can pass through q. Merely comparing unrestricted spectra would not suffice.

The new scaffold alone has no C4 (check pairs of common neighbors) and no C8 or larger dyadic cycle: removing the leaves p,r leaves only seven vertices. The accompanying exact finite replay verifies its path spectra and C4 check directly. All cycles wholly in F are old. Any other simple cycle switches between scaffold edges and F edges an even positive number of times. Switches are at distinct vertices in {p,q,r} by simplicity, so there are exactly two, yielding exactly one exterior path and one scaffold path. The comparisons above forbid a dyadic length in all three unordered boundary pairs.

The new graph is therefore dyadic-free. Take two copies and identify only their copies of c. The result has minimum degree ≥3, still no dyadic cycle, and order 2m−1, contradicting minimality.

This excludes only a common exterior neighbor of a matched pair xi–yi in the chordless exceptional interface. It does not eliminate a single common exterior neighbor for an unmatched pair or the four-distinct-joint case.
