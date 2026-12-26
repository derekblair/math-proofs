# Deficit-17 order27/host51: complete positive inward lane

**Scope.** At order 27 let the marked p have exactly ten incoming components and a reserved outgoing singleton. All normalized signed words of positive inward excess are covered in every tournament on 51 vertices. This does not cover zero inward excess, count all qualifying classes, or assert the full order27 theorem. No new sharp branch cap is used or claimed.

## Same-volume predecessor, no preserved median mark required

Let e>0 denote the excess spent on inward nontrivial components. There are D=10+e vertices in the inward forest, and O=26−D outgoing vertices including the reserve. Replace the entire inward forest by D ordinary inward singleton leaves at the same p. The replacement target has the same order 27, its original outward signs and components, and opposite degree D≥11 at the reserved leaf. It therefore belongs to the complete independently replayed order27 deficit16 theorem (p need not be the mark used by that theorem). In any embedding of this replacement target the designated D singleton images form a subset of N⁻(p). If the true inward forest packs in every D-vertex tournament, replace the singleton images by a copy of its rooted forest in that subset, retaining every outward vertex. Every root-to-p sign holds throughout the D compatible seats. This argument requires no inherited centered median witness, no collapse of one marked branch, and no root-preservation hypothesis.

To pack jobs in a fixed neighborhood, sort by decreasing excess u−b, where b is the order and u the known unavoidability cap. An adjacent exchange proves this order minimizes the required maximum running load (previously placed count plus u). Append the ordinary unit jobs. Use 2b−2 for orders 2…15 and the verified order16 cap31. The exact enumeration of all 658 inward nonsingleton size partitions (including e=0) gives just ten overloads for positive e:

```
e11: [12]
e12: [13]
e13: [13,2], [14]
e14: [14,2], [15]
e15: [14,2,2], [15,2], [14,3], [16]
```

Five of these are direct same-seat substitutions from the [independently audited order27 high-inward deficit16 proofs](https://github.com/derekblair/math-proofs/pull/234). Their actual host51 argument leaves the following pools in N⁻(p) after placing the same large branch:
* [13,2] from the old B13 plus ten ordinary incoming leaves with outward volume3. Replace two spare ordinary incoming singleton images by the order-two job.
* [14,2] from the old B14 plus ten ordinary incoming leaves and two outgoing leaves. Same substitution.
* [14,2,2] and [14,3] from the old B14 plus order2 and nine singleton incoming jobs with one outgoing leaf. The eleven leftover compatible seats may be used in either new layout. Two order-two jobs each have exact cap2; an arbitrary B3 needs at most four of the eleven seats and subsequently leaves eight unused for its incoming singleton jobs.
* [15,2] from the old B15 plus ten ordinary incoming singleton jobs and one outgoing leaf. Same order-two substitution.

Those proofs permit any distinguished large-branch root; a branch hosted entirely in N⁻(p) automatically supplies the required root arc even after a leaf repair.

## The lone order12 row

Here D=21 and the entire outgoing forest consists of five vertices including the reserve. At most six out-neighbor seats suffice to pack it: the maximum job order is four with cap6, and one can first place it on six seats and take the reserve from the remaining two; all smaller job partitions fit even on five. Its full outward torso with p has order6 and cap10.

If p has at least 22 incoming and six outgoing neighbors, use B12/22 and pack. Otherwise the high indegree≥22 set A has outdegree at most five throughout, so |A|≤11 by internal edge averaging. If |A|≥10, embed the full torso inside A by the cap10 theorem. Its p image has at least (51−|A|)−5≥35 incoming neighbors outside A. Place B12/22 and nine incoming leaves there. If |A|≤9, work in its complement H of order Q≥42 with indegree cap21. Degree averaging forces Q=42 or43 and maximum m=21. There is at most one low vertex of indegree≤10 (it spends at least eleven of the degree deficit, at most21). For maximum p, delete any nonroot leaf of B12 and place B11/20 wholly in S=N⁻_H(p) avoiding that possible low. Its parent has at least eleven predecessors (at most ten other branch vertices used, and p is not its predecessor) and at least Q−1−21≥20 successors (p and the other ten used vertices cannot exhaust them). Restore its sign-correct leaf. At most twelve p-predecessors were used; nine remain for the inbound singleton leaves. The p successors in H lose at most one to this repair, still giving at least six for the whole outward forest.

## A median-protected score lemma for the other lone rows

The other rows are B13 with O=4, B14 with O=3, B15 with O=2, B16 with O=1. Their outward forests pack in their exact O seats; at worst the O=4 case has a B3 plus the reserve, and B3/4 leaves one unused seat, or all jobs of sizes at most two. First try a p with at least U_B in-neighbors and O out-neighbors (U_B is 24,26,28,31 respectively); all desired seats fit. If absent, discard the set of vertices whose indegree is at least U_B. Each such vertex has outdegree ≤O−1, so their count ≤2O−1 by internal average outdegree. The remaining H has Q≥52−2O vertices and maximum indegree m≤U_B−1. Also m≥ceil((Q−1)/2)≥D=26−O. Since Q−1−m is at least twenty except that the B16 row may have nineteen, every working maximum vertex has enough successors. If the original branch's refined few-leaf cap is at most m, embed it directly. Otherwise trim k distinct original nonroot leaves and use the known reduced-branch cap c. Trimming cannot increase the leaf count: every newly exposed leaf can be charged to a different deleted leaf with that parent.

Call the K vertices with indegree≤B−2 low. Consider a prospective hub p of indegree a≥D, with Q−1−a−k≥O so as to reserve its outgoing jobs after all repairs. Let K' be the number of lows in S=N⁻_H(p) and E=a−c the exclusion budget. Either exclude all lows if K'≤E, or take a maximum-forward order of the S-low subtournament and exclude its first E vertices. Each remaining low at position j≥E (zero-based) receives at least ceil(j/2) from earlier positions and at most j−E of these from unexcluded ones. Thus it has at least E+1−ceil(K'/2) protected predecessors. For K'≤2(E+1−k) this protects at least k. Embed the reduced branch in the remaining S; any parent image of an inward missing leaf has k free sign-correct choices, either protected or by total indegree≥B−1 and at most B−k−1 other used branch vertices. The hub p cannot be its predecessor. Every outgoing parent has at least Q−1−m successors and at most B−k occupied possible successors including p, so also at least k choices. Greedily seat the k deleted leaves, and then use unused p predecessors/successors for the singleton and outward forest quotas. This rediscovers the threshold K'≤max(E,2(E+1−k)).

**The distinct-parent improvement (only B16, original leaf count four, trim three).** If trimming the three chosen nonroot leaves reduces the leaf count, the 13-vertex core has at most three leaves and is 14-unavoidable by the path and Céroi–Havet theorems. All such profiles not directly covered by cap28 have m≤27; the entire-safe pool after excluding every S-low at a maximum p has at least14 vertices (finite integer check below; in fact ≥18), and the outgoing margin is ample. If trimming retains four leaves, each deleted leaf has a distinct parent: three original leaves were lost and three new core leaves were gained, each needing a different parent. In this case allow at most two retained lows and require just two protected predecessors per retained low. First attach any missing leaf that points into a low parent. There are at most two such leaves because their parents are distinct. Each has ≥2 protected choices so both seat greedily. Only thereafter attach all remaining leaves: incoming high parents start with ≥3 options; outgoing parents have at least three options regardless of their scores. Thus for `k=3,c=22` also allow

```
K' ≤ min(E+2,2(E−1)).
```

This joins the previous alternatives, not replaces them. It is precisely the improvement that closes the last score profiles and needs **no** order13 host21 or order16 four-leaf host27 cap. The order13 four-leaf cap22, order12 five-leaf cap20, and order11 six-leaf cap19 are the already sealed independent order28 small-cap inputs. The basic few-leaf formula is the integral [Dross–Havet proof](https://arxiv.org/pdf/1812.05167#page=8), using n+ℓ−1+γ with γ≤(n+ℓ−2)/2, and [Céroi–Havet](https://www.sciencedirect.com/science/article/pii/S0166218X03003664) plus the oriented path bound for at most three leaves. These are applied only to valid smaller oriented trees. Explored stronger cap searches were stopped and are not premises.

## Integer proof of existence: a compact rational slope bound

Fix a feasible (Q,m,ℓ,K). Let D_tot=Qm−Q(Q−1)/2. For each degree a=m−z at deficit z, compute the best permitted count F(a) of lows in S by maximizing the thresholds above over possible k, with the trimmed cap and successor reservation checked. If there is no successful hub, each outsider at deficit z has at most K−F(a)−1 out-arcs into the low set (or at most K if not an eligible candidate). Negative caps forbid that deficit. This follows because its actual low in-neighbor count is K minus those out-arcs. Let c(z) be that numeric cap.

Write R for the total deficit of all Q−K outsiders. It is between zero and D_tot−K(m−B+2). The number of arcs from outsiders into lows is exactly

```
mK − D_tot + R − K(K−1)/2
```

by summing low indegrees and removing internal edges. Take z0 as the smallest permitted outsider deficit and choose a rational nonnegative slope p/q at least (c(z)−c(z0))/(z−z0) for all larger permitted z. Adding the individual affine bounds yields

```
q · exterior-arcs ≤ q c(z0) (Q−K) + p · (R−z0(Q−K)).
```

The finite checker uses only signed integer cross-products. It exhausts Q,m,ℓ,K,R in their derived ranges and rules out all no-successful-hub cases by this inequality. It also validates the small B12 high-set and the B16 four-leaf-drop bounds, and regenerates the 658 left partition cases. Counts of remaining arithmetically possible profiles before the final contradiction: B13 1,328; B14 7,018; B15 21,311; B16 51,234. All are excluded, with no external census or shape assumption. The checker reports SUMNER-DEFICIT17-ORDER27-ALL-POSITIVE-INDEPENDENT-CHECK-PASS. In each case the actual embedding then exists by the preceding constructive leaf repair. Thus all e>0 n27 words are verified. The e=0 zero-inward lane is expressly not implied.

Reproduce with `node positive-score-control.js` using the companion source. No remotes changed.
