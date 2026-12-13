# E=41 plus both odd defect-degree sizes 8 forbids every repair of size at most 7

Let G be square-free on Q8 with 683 retained edges and 41 even squares. Suppose each parity side of its signed defect graph has exactly eight odd-degree vertices. Then G has no odd-square repair of weight at most seven, whether or not its boundary was normalized. Any allowed repair therefore needs at least nine toggles. The [canonical ≤7 companion proof](CANONICAL.md) already excludes every repair with exactly two odd endpoints. Here only the noncanonical boundary remains. This does not exclude larger repairs or settle 683.

## Compact exact shape inventory

An E=41 repair of weight at most seven has weight exactly seven (each edge covers seven squares, and the parity is odd). The odd-degree vector on either side of its repair graph R is a lift under M=I+A(Q7) of the opposite defect odd-degree vector. By the defect-code classification for weight eight, it differs from a singleton anchor by a codeword in ker M, of minimum nonzero weight eight. Every side of R has at most seven odd vertices. Thus on a noncanonical side all seven endpoints are distinct, the anchor is not one of them, and their seven positions together with the anchor constitute one weight-eight codeword, which is an entire ambient neighborhood. Translate the associated center to 0 and put the omitted anchor on axis 0. Its seven endpoint leaves are e_i for i=1,…,7. For each choose its one R-neighbor independently in the form e_i+e_(j_i) with j_i∈{0,…,7}; if j_i=i that neighbor is 0. These 8^7 assignments exhaust all shapes up to coordinate relabeling and translation, including the possibility that both sides are noncanonical.

No square has more than two R edges, because each of its two leaf-parity corners has at most one, and the two R edges from leaf i and leaf k share their unique cube square precisely when j_i,j_k∈{i,k}. Consequently E=49−2 times the number of such pairs, so E=41 requires exactly four. On the other side, retain a degree-parity shape only if it has one odd vertex (canonical) or seven distinct endpoints belonging to one cube neighborhood (noncanonical), as above. This last membership test is exact by trying each of eight ambient neighbors of the first endpoint as center. Permute seven used leaf axes simultaneously in choices and endpoint labels; marking the full orbit is safe because the predicates are invariant under this action. The exact integer replay finds exactly one admissible orbit with one noncanonical side (630 labeled assignments), and none with two.

With the normalized representative printed by the code, the seven edges are
    2–130, 4–68, 0–8, 0–16, 32–40, 64–68, 128–130.
Apply the same exhaustive chord and endpoint-degree tests as the canonical proof, with the following precise scope. For endpoint set V, every cube edge induced by V has its retained status enumerated in H, and each fully visible square must be odd in H and not full in G. For an added repair edge uv use upper blocker count b (only squares containing one or more other repair edges, all deleted), with endpoint constraint d_H(u)+d_H(v)≤7+b. Use endpoint incident degree bounds, one-vertex flip lower bound, and the exact partial degree-penalty bounds on both parity sides. Finally check simultaneous gauge flips in H of every subset U of V. The possible gain is Σ_(v∈U)(8−2d_H(v)) plus two for each retained edge inside U minus two for each absent ambient edge inside U (an internal edge was counted twice but is actually unchanged). H is odd-square, so an improvement above 682 is forbidden. This finite test does not require choosing any of the outside signs.

The single orbit gives 64 possible repair masks and 512 surviving chord statuses, eight local degree assignments, and four after all endpoint-subset flip inequalities. In all four, a=7 (all repair edges are additions to H), so H has 676 edges. On the ordered endpoint list
    (0,2,4,8,16,32,40,64,68,128,130)
the H degrees are
    (3,4,4,4,4,3,4,4,3,4,3),
and the edge 0–32 is absent.

## Global odd-optimum contradiction

The three even vertices 0,68,130 of degree three in H are pairwise nonadjacent. Flip the sign on all edges incident to those vertices, obtaining another odd-square graph H' with 682 edges: each degree-three vertex flip gains two, and the flips have disjoint edges. At this optimum the exact field identity gives per-side Σ(d−5)(d−6)/2=1, so each side has at most one degree-four vertex and, if there is one, every other vertex on that side has degree five or six.

The odd vertex 32 has just one flipped neighbor, vertex 0, and 0–32 was absent. Its degree therefore rises from three to four, occupying the unique odd exceptional slot. The degree-four H vertices 2,4,64,128 each see exactly two flipped neighbors (0 and one of 68,130), so each must gain two to reach degree at least five in H'. Thus both edges at each of those vertices must have been absent in H, including its edge to 0. We also know 0–8 and 0–16 are absent (they are pure additions in R) and 0–32 is absent. These are seven distinct absent edges at 0, impossible since d_H(0)=3. The last orbit is therefore eliminated.

The exact Node replay includes the independent canonical replay and prints all four final patterns, with assertions for the common degrees and absent edge. No end-to-end Lean verification or world-priority claim.

Run `bash REPLAY.sh` for both literal Node checks.
