# At least 33 even squares in any 683-edge candidate in Q8

Any square-free spanning subgraph of Q8 with 683 retained edges
has at least **33 even coordinate squares**. An even square has
zero or two retained edges. This is an unconditional constraint
on the outstanding **683-edge case**: unlike the separate
degree-five/six certificate, it applies to every degree profile.
It does not exclude 683 edges or settle Erdős #86. The proof is
computer-assisted and is not formalized in Lean.

## Necessary identities

Write E for the number of even squares, z for empty squares, and
o for squares containing precisely two opposite retained edges.
We use the [earlier checked empty-square bound](../EMPTY6.md) z≥6. No prior lower bound on E is used.
E is odd because an edge belongs to seven squares and there are
1792 coordinate squares in all. Set u=(E−23)/2. Suppose for a
contradiction that E≤31, so u≤4. The exact sum of the local
even-square counts over the 1120 coordinate four-faces is
15E=345+30u.

The published extremal upper bound of 683 in
[Zhou et al., §5](https://arxiv.org/html/2611.27284v2#S5)
implies that a candidate with 683 edges is inclusion-maximal;
in particular it has no isolated vertices. On either parity
side its degree counts p_d, d=0,…,8, have p_0=0, sum 128 and
degree sum 683. Equation (5.1) of that paper yields the two budgets
1149 and 82 per side, for the respective coefficient lists
(735,534,333,177,66,0,0,105,345) and (40,30,20,11,4,0,0,5,16).
The checker enumerates 783 admissible parity profiles by choosing
degrees other than 5 and 6, then solving those two counts by the
normalization and degree sum. We allow any two such profiles.

Let n_d denote the combined counts. The 3-star count is
Σ_d binom(d,3)n_d and the adjacent-edge-pair count is
Σ_d binom(d,2)n_d. An ambient square contributes its number of
adjacent retained pairs, which is 0,0,0,1,2 on respectively
empty, one-edge, opposite two-edge, adjacent two-edge and
three-edge squares. Therefore
     
    Σ_d binom(d,2)n_d = 7·683 − 1792 + z − o
    z − o = 1 + Σ_d ((d−5)(d−6)/2) n_d.

The second identity uses binom(d,2)=5d−15+(d−5)(d−6)/2.
All terms in the last sum are nonnegative. In particular the
difference z−o depends on the **actual** two parity profiles,
not a degree-five/six assumption.

For an ambient edge uv with retention r, each other direction
gives a three-bit state recording the perpendicular edge at u,
the perpendicular edge at v and the translated parallel edge.
The multiset of the seven states, up to endpoint reversal, is a
root. A retained root cannot contain state 7; a missing root
must contain it, by maximality. At a degree-one endpoint of a
retained edge the seven states are forced: each missing edge at
the leaf must already lie in a would-be square using the leaf's
sole incident edge. The permissible full histograms form 1751
root orbits. We use the ambient edge 3-of-7 identities of
[Zhou et al., Appendix B.2](https://arxiv.org/html/2611.27284v2#A2.SS2):
choosing an ambient edge and three external directions is
equivalent to taking a four-face and an ambient edge of it.
Further, roots have 8n_d total endpoint incidences of degree d,
and dn_d incidences of degree d at retained roots. There are
683 retained and 341 missing ambient roots.

The other rows are the exact fifteen edge-pair Fourier
inequalities and the three-face and four-face gluing relations
from [the moment notes](../MOMENTS.md) and
[the four-face notes](../FOUR-FACE-GLUING.md), without fixing the
global degree histogram. In particular an induced four-face has
degree-j histogram sum
Σ_d n_d binom(d,j)binom(8−d,4−j), which allows isolated local
vertices. Each three-face belongs to five four-faces. A parallel
edge pair at fixed distance three, or nonparallel pair at common
fixed distance two, belongs to precisely one four-face; these
are the two pair quantities newly visible in Q4 compared to Q3.

## Separation

The attached integer multiplier list is a rational dual in scale
10^6, with signs checked against the reconstructed equality,
lower-bound and upper-bound rows. Consequently its evaluated
left-hand side is at least the exact linear combination of the
right-hand sides. To upper-bound that same expression, we maximize
the pair counts in their respective allowed intervals; use total
three-face mass 1792; use the exhaustive parity profile roster,
grouped by its defect penalty and linked by o=z−1−penalty with
z between 6 and E; use u≤4 with its nonnegative coefficient; and bound ambient-root
contributions separately over retained and missing root orbits.
It remains necessary that the contribution of the four-faces
be at least 2,699,749 in the integer scale.

The exact C++ pricing program splits each four-face into two
square-free three-cube layers, reduces the ordered layer pair
simultaneously under the 48 three-cube isometries, and tries
every joining subset independent in the intersection of the
layers. This is a necessary-and-sufficient union construction:
only a parallel pair of retained layer edges together with
their two joining edges makes a crossing square. All score
features are invariant under simultaneous relabelling, and the
connector choice has no symmetry restriction after the layer
pair is chosen. All 179,136 ordered layer-pair orbits and all
26,135,353 marked completions are scored, **including those with
an isolated vertex**. The exact maxima are at most 6 for every
four-face with fewer than 16 even squares, and at most 335,374
over all four-faces.

## A cap on simultaneous high scores

Distinct coordinate four-faces meet in at most a three-face, so
they share at most six squares. If k four-faces have scores above
6, choose 16 even squares from each. Let a_s be the number of these
chosen subsets containing an even square s. We have Σa_s=16k.
The total of a_s squared counts the incidences plus twice the
intersections of the chosen subsets, hence is at most
16k+6k(k−1)=6k²+10k. With at most 31 even squares in the whole
graph, Cauchy–Schwarz gives (16k)²≤31(6k²+10k), so k≤4
(the zero case already qualifies).

It follows that the total four-face score is at most
1120·6+4·335374=1,348,216. The strict integer separation margin is
1,351,533, contradicting the hypothesized E≤31.

Run `bash replay.sh` with Python 3.10+ and a C++17 compiler. No
numerical solver, original phase-I discovery data, or precomputed
four-face catalogue is needed to replay. The theorem strengthens
the general lower bound on E; the separate conditioned bound of
35 remains stronger when all degrees are five or six.
