# Exact Hamilton-path endpoints in GP(3k,k)

**Classification.** For every integer $k\ge1$, two distinct vertices of $GP(3k,k)$ are the endpoints of a Hamilton path unless $k$ is even and both vertices are on the outer cycle with indices of the same parity. Thus the entire odd diagonal is Hamilton-connected. At even $k$, the stated outer pairs are the only exceptions, not a prohibition on arbitrary same-parity pairs.

This is a written constructive proof with Lean-kernel-checked finite data. The unbounded splicing argument and the graph-level necessity are not yet formalized in Lean. No priority claim.

## Coordinates and the obstruction

Write a vertex as $(i,r)$ with column $0\le i<k$ and row $0\le r<6$. Rows $0,1,2$ are the outer vertices with indices $rk+i$; rows $3,4,5$ are their corresponding inner vertices. Within a column, the three spokes join $r$ to $r+3$, and the inner rows form a triangle. Between successive columns the outer rails preserve their row. On closing the outer cycle from column $k-1$ to column zero, each rail advances its row by one modulo three. This is exactly the usual $GP(3k,k)$ graph, including (k=1).

Suppose a Hamilton path has two outer endpoints. Each triangle has an even, nonzero number of selected spoke edges: even by summing its path-degrees (all two), and nonzero because the path is connected and the graph has other vertices. Its three available spokes force that number to be two, and all three triangle vertices then form a contiguous path. Contract each such subpath, including its two selected spokes, to a single chord of the outer cycle. The resulting Hamilton path has $3k-1$ edges, precisely $k$ of which are chords, hence $2k-1$ outer-cycle edges. If $k$ is even, every chord joins indices of the same parity, whereas every outer-cycle edge reverses parity. The two original endpoints therefore have opposite parity. The impossibility is already established in the literature by contraction; the proof below supplies the paths in the other cases.

## Four columns can replace any cut with one or two selected rails

Consider a cut just after any column, including the seam. The path uses between zero and three outer edges across that cut. For each of its six possible nonempty proper rail masks, the certificate lists disjoint paths through a four-column segment. Every one of the 24 new vertices appears exactly once. The path for each selected rail $r$ starts at row $r$ in the first new column and ends at row $r$ in the last new column. It uses only legal inner-triangle edges, spokes and straight outer edges. No path is needed for an unselected rail.

Insert the four columns after the cut. Replace each old used crossing edge by the path for its rail, attaching its two ends along the new outer edges. For an internal cut both attachments preserve the row; at the old seam the right attachment makes the original cyclic row shift. These replacements are made in the order the old Hamilton path traverses the old crossing edges (reverse the gadget path on backwards traversal). Their interiors are disjoint and contain every new vertex, so the expanded sequence is still a Hamilton path. Between the last inserted column and the old right column the rail mask is the same as at the original cut. The insertion therefore repeats arbitrarily many times at one site and preserves every other site's mask, after shifting its column number.

## Finite capture of all endpoint cases

Translate outer and inner indices together modulo $3k$ to place the first endpoint in column zero, at row $e=0$ or $e=3$. Let the second endpoint have column $d$ and row $f$. If $d=0$, necessarily $f\ne e$; reduce the number $k-1$ of unmarked columns after the two endpoints. If $d>0$, reduce the two gaps $p=d-1$ and $q=k-d-1$ independently. For each gap $x$, keep zero as zero, and otherwise replace it by $1+(x-1)\bmod4$ in ({1,2,3,4}). The discarded length is a nonnegative multiple of four. This preserves the parity of $k$ and $d$; at even $k$, the index parity of the second endpoint is its column parity.

For every allowed reduced endpoint case, the certificate contains an explicit Hamilton path. In each nonzero reduced gap, it identifies a cut carrying a nonempty proper rail mask. For $d=0$ the cut is after the marked column and may be the seam. For $d>0$, the first gap's cut is after the first marked column and at or before the second marked column, and the second gap's cut is after the second marked column and may be the seam. Applying the four-column insertion at these sites recovers each original gap and shifts each endpoint exactly as needed. This proves sufficiency for all $k$ from the finite table, without an assumption about unbounded enumeration.

## Reproduce

- `lean PetersenTriangleBase.lean` (Lean 4.34.1) kernel-checks the cardinality reduction, all 334 endpoint rows through reduced order $k\le10$, and the six insertion gadgets. The endpoint checker verifies literal edge adjacency, endpoints, length, distinctness, in-range vertices and usable cuts. The gadget checker verifies literal adjacency and disjoint spanning row paths. Only standard axioms appear in the printed audit; no native decision shortcut.
- `node audit.js compact.json` independently reads the edge words, reconstructs the literal paths and rail gadgets, verifies exhaustive reduced-case coverage, and replays 3,430 literal paths with zero to three insertions per applicable gap. The unchanged check function was replayed separately in V8. The test repetitions illustrate the proof; the combinatorial insertion argument handles arbitrary repetition.
- `node generate.js` regenerates the path and mask witnesses by a three-rail frontier transfer. The independent audit does not use that transfer to validate the certificates.

## Literature and scope

[Vanderspek, Conjecture 1.6](https://uwaterloo.ca/combinatorics-and-optimization/sites/default/files/uploads/documents/loretta-v.pdf#page=8) gives the larger Hamilton-connectedness program and lists small diagonal cases. [Hung et al., Proposition 4.2](https://doi.org/10.1016/j.mcm.2012.07.022) establish the even-diagonal non-Hamilton-connectedness via triangle contraction. [Pensaert's thesis](https://uwspace.uwaterloo.ca/items/9349e19e-79a4-4dd1-8249-3ccc53beb909) puts forward the distinct stricter-region conjecture $n>3k$ and proves the $n=3k+1$ family. This report does not solve that broader conjecture. A focused public source check was performed; no claim of publication priority. End-to-end Lean graph gluing and obstruction are separate next steps.
