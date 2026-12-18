# Every twelve actual pair signatures force arbitrary balanced loads

Let a finite cubic tree with six possible leaf marks contain twelve pairwise vertex-disjoint rooted twigs with distinct two-label supports. Every balanced target of six loads over F2² is attainable by a proper nonzero hue assignment to the physical edges, and hence the marked quotient has a nowhere-zero four-flow. No topology, robustness or root-stem condition is imposed.

The missing three signatures form a three-edge graph on six vertices. Up to isomorphism the five patterns are three disjoint edges, a two-edge path plus a disjoint edge, a three-edge path, a three-star, and a triangle. This exhausts connected alternatives with three edges (star, path, triangle) and disconnected alternatives (component edge counts 2+1 or 1+1+1). We prove all five cases. It does not settle the six-mark problem.

## Adaptive rank setup

Collapse each selected pair-only twig to a separate tagged physical leaf. At its fixed nonzero stem hue c the original twig can realize either literal relative cherry load (the other two nonzero hues in opposite orders). Consequently it supplies the independent toggle column c*(e_i+e_j) in the ten-dimensional balanced load space. Full rank implies any balanced target; restore the actual nested twigs via their relative profiles. Everything reduces to finding legal proper stem hues of full rank.

As in the independently verified K6-minus-one theorem, full rank fails exactly when a nonconstant dual assignment z_0=0,z_1,...,z_5 in F2² annihilates every available column. Whenever z_i differs from z_j on a present signature edge, this forces its hue to the unique nonzero perpendicular to z_i+z_j. There are 1023 normalized dual assignments. For a uniform proper cubic tree the shape-independent probability of k>=2 prescribed leaf hues is at most 1/(3*2^(k−2)), with factor 1/2 improvement if their XOR is nonzero or they are monochromatic with k>=3 (not both factors). See the prior exact theorem for the normalized recursive probability proof. That result is the only external mathematical dependency beyond the local pair-profile lemma, also proved there.

We choose certain small physical groups of the tagged leaves, replace each whole subtree by a single leaf on its stem, and draw a uniform proper colouring of the remaining ordinary core. Then pick the groups' tag colours ADAPTIVELY after the core has been sampled, using the legal local options described below. Unselected side subtrees removed with a group can take the third nonzero hue at each internal fork; their loads will enter the eventual linear correction. No probabilities are imposed on adaptive local options.

For fixed group-parent hues, each joint local option fails if there is some compatible nonzero dual. Its exact failure OR is the set of that option's compatible partial prescribed hue patterns on all remaining tagged stems. Failure of every local option is the AND of these ORs. Compute in disjunctive normal form by unioning compatible partial patterns, discarding conflicts and dropping patterns subsumed by weaker ones. Alternatively use masks of local options survived by each dual; choose an uncovered option, branch over all compatible duals covering it, and recurse until the merged partial requirements cover all options. Exact memoization and subset absorption are safe. These two methods implement the same exact Boolean event. Append all group-parent prescriptions, use the proven uniform probability bound for each resulting term, and sum. Projecting overall palettes down to parent-hue equality types gives multiplicity 3 if all same, 6 otherwise for up to three parents (only types that actually use at most three hues). Strict total <1 suffices. No runtime cutoff.

## Physical geometry and local colour simulations

In the minimal physical subtree spanning the twelve tagged leaves, suppress all degree-two vertices. This is an unrooted cubic selected tree with twelve leaves and ten internal vertices. In its internal-vertex tree a degree-one vertex corresponds to a **sister group** of two tagged leaves joined to the same branch by their pendant paths. There are at least two distinct sister groups and their physical rooted components are disjoint.

On a pendant path, h internal degree-two vertices in the selected tree give h proper K3 transitions. For h=0 endpoints equal, for h=1 different, and for h>=2 any two hues are possible (two steps via a third hue, then induction). A sister group with stem s has ground child hues t,u, the other two. If neither path is h=1, retain the respective ground hues; if both are h=1, exchange the two distinct ground hues along their paths. Thus either case admits the standard local T model (both orders of t,u). If exactly one path has h=1, keep the other ground hue u and let the length-one output be s or u, giving the asymmetric A model with the length-one role first. This is a legal subset of physical possibilities, no rank loss inference for other allowable options.

A **cap** adds one extra selected leaf to a sister group: its end fork is adjacent in the internal-vertex tree to a degree-two vertex, and that vertex has exactly one tagged pendant path. The cap root is this latter vertex, with children headed to the sister fork and to the new singleton tag. At a fixed cap stem choose the other two ground hues in either order. Along the shaft to the inner sister fork and along the new pendant shaft, separately choose equality if path length h=0 or >=2, and choose either unequal hue if h=1. Then use the sister's T or A local model at the determined inside stem. The connect and pendant flag bits in the source encode exactly these h=1 conditions. This is legal even through arbitrarily long actual paths. A cap at an endpoint of the internal tree consumes only its three stated tags, leaving any other chosen sister groups disjoint.


## Stem-literal projection

For each fixed vector of parent hues the DNF describes exactly the assignments on the untouched tags for which all allowed adaptive options are rank-deficient. Restore all six palette permutations of every normalized parent-hue pattern (duplicates do not matter) and append the corresponding parent constraints. This gives one global DNF on the touched parent leaves and untouched tags, all distinct in the contracted physical core.

Now, for each subset of parent leaves, delete all literals on its complement from every term. A term becomes weaker and the resulting OR covers the original bad event. Remove repeated and subsumed terms *after* this projection, and use the shape-independent leaf probability bound on each actual surviving partial prescription. A zero-literal prescription costs 1, a singleton costs 1/3. The minimum union upper bound over the choices of deleted parent leaves is still valid. The projection avoids charging one bad event separately for irrelevant parent values. It does **not** assert that the actual parent hues are independent or conditioned uniformly.

The bound strictly below one proves that there exists at least one proper core colouring admitting a legal adaptive option of full rank. A linear solve for the desired balanced correction and independent restoration of all twelve pair twigs gives the theorem.


## At least one physical fork gives an improved two-leaf bound

The probability bound used before for a prescription of two equal hues was 1/3. Here every contracted core considered still has at least eight ordinary leaves: two local caps consume at most six of twelve tags and add two cap-parent leaves. In particular, two prescribed core leaves cannot be joined by a tree with no internal vertex. Distribution of the first hue is uniform on three nonzero possibilities. Each step between successive edges of their joining path is a uniform choice among the other two hues: conditional on the incoming edge colour, the local order of the two remaining colours at that fork is uniform and independent of choices at past forks. An internal path fork is always cubic, because the ordinary core has already absorbed or arbitrarily coloured unselected side branches and is not path-suppressed for this sampling.

After the first step each marginal probability is at most 1/2; applying another step replaces one coordinate by the average of the other two, preserving that maximum. Thus any prescription of two hues (including two equal colours) costs at most 1/6. It is used only in the final three-star double-cap shard; every other call uses the original prior probability lemma. No stronger joint distribution or independence across multiple leaves is claimed.

## Complete exact geometry

In the reduced tree the 12 tags give 10 internal vertices. Its internal-vertex tree has at least two degree-one vertices, giving disjoint sister groups (by minimum selected subtree and cubic suppression).

1. Enumerate all unordered arrangements of two disjoint sister groups, each with its T or two ordered A modes. Partition each graph's placements by its full automorphism action. Test each orbit with the projected bound.
2. If at least three sister groups occur and none of their pairs has been certified, all three form a triangle in the completely enumerated labelled hard-pair graph. Check all its triangle orbits. If at least four sister groups occur, and none of their triples passed either, they give a quadruple all of whose triples are hard. No such labelled quadruple exists in any missing graph, tested by extending all labelled hard triples by all disjoint fourth groups.
3. If there are exactly three sisters and all pairs and the triple are hard, the internal tree has three degree-one, one degree-three and six degree-two vertices. It is a subdivision of a three-arm star, so at least one sister arm has an adjacent degree-two vertex. Any such choice supplies a single three-tag cap. For every hard triple, loop over all three choices of group, all six remaining tags and both binary path flags. Every needed row is strict.
4. If there are exactly two sisters, the internal tree is a path with eight intermediate vertices. Both sister groups have an adjacent third tag, and these tags are distinct. First try one end cap, testing both endpoints, all eight leftover tags, and all four flags. If any end gives a certified row, stop. If neither does, combine the corresponding two hard single-cap rows for the same orbit representative, enforcing distinct added tags. This Cartesian product makes no assumption about how other tags lie on the path. It enumerates all still-needed double caps, and every needed row passes.

Exact input counts below are per missing graph in the stated order. “Hard” means the weaker bound did not certify the shape, not counterexample.

| Missing graph | Pair orbits / hard | Triple orbits / hard | Single caps / hard | Double caps tried | Triple caps tried |
|---|---:|---:|---:|---:|---:|
| Matching | 318 / 14 | 38 / 0 | 896 / 0 | 0 | 0 |
| 2-path + edge | 3538 / 176 | 463 / 6 | 11264 / 5 | 0 | 432 |
| 3-path | 3419 / 165 | 418 / 19 | 10560 / 28 | 26 | 1368 |
| 3-star | 1287 / 200 | 678 / 87 | 12800 / 1220 | 2415 | 6264 |
| Triangle | 451 / 20 | 35 / 3 | 1280 / 4 | 1 | 216 |

The remaining double-cap rows in these cases have maximum bound respectively empty, empty, 2,113,536, 2,162,688, and 786,432, on denominator 3,145,728. Every one of the 8,280 triple caps is strict. The worst bound in that shard is 2,949,120 / 3,145,728. All topology branches are now covered. Uniform sampling of the ordinary core, trying a finite set of local options and exact XOR elimination also gives a Las Vegas construction with bounded expected trials.

## Consequence for robust six-mark counterexamples

Combining the theorem with the global two-same-pair twig repair, a robust six noflow tree has no more than eleven mixed cherries after monochromatic cherry suppression. Otherwise any twelve distinct cherries realize zero loads. Under the previous marked-Menger/even-word compression, with at most eleven cherries there are at most 20 retained internal junctions and 19 shafts. Protect at most 200 marked-pendant entries, leaving at most 219 gaps of 63 sites each. This yields at most 2*(20+200+63*219)+2 = 28,036 physical vertices. This inherited finite bound does not provide a full search or show that a physical simple cubic graph counterexample exists.

## Verification

The replay generates all geometry input without canned result tables. Run `sh replay.sh` with Python 3, C++20 and Lean. The DNF bitset-product primary and packed-mask-cover auditors compare every shape's exact score. The external exact finite verification is not a Lean kernel theorem. Ordinary Lean checks the projection and conjunction logic, palette moves, geometry arithmetic and the finite numeric kernel calculation.
