# Proof (Peter's argument; Lean module names in brackets)

Let G be a finite connected distance-regular graph with intersection numbers b_j, a_j, c_j. Let x, y be
vertices with d = d(x,y) and a_d = 0. Layers are as in arXiv:2612.06772 §3. "Outward" means Γ⁺ and "inward"
means Γ^g (at distance d−1).

**Step 0: the same-level layers are empty** [`star_eq_empty`]. Γ*_x(y) consists of the neighbours of y at
distance d from x; there are a_d = 0 of them. Symmetrically Γ*_y(x) = ∅. Hence Γ⁻¹ = ∅ on both sides, and B⁻¹
is empty.

**Step 1: neighbours of y split as inward or outward** [`nbr_cases`]. A neighbour w of y has d(x,w) ∈ {d−1, d, d+1},
and d is excluded by Step 0.

**Step 2: inward vertices are at distance exactly d from outward ones** [`inward_dist`]. Take u ∈ Γ⁺_y(x)
(u ~ x, d(u,y) = d+1) and w ~ y with d(x,w) = d−1. Then d(u,w) ≤ d(u,x) + d(x,w) = d, and
d+1 = d(u,y) ≤ d(u,w) + 1, so d(u,w) = d.

**Step 3: B⁰ is regular on the full outward layers** [`key0`, `key0'`]. Fix u ∈ Γ⁺_y(x). Since d(u,y) = d+1,
exactly c_{d+1} neighbours w of y satisfy d(u,w) = d. By Steps 1 and 2, these are all c_d inward neighbours, plus
the outward w with d(u,w) = d. So u has exactly k := c_{d+1} − c_d outward partners at distance d. The same holds
with x and y exchanged.

**Step 4: Γ⁰ is all or nothing** [`L0_all_or_empty`]. Γ⁰_y(x) is defined by witness membership: u ∈ Γ⁺_y(x)
with some outward partner at distance d. By Step 3, if k > 0 every outward vertex has one, so Γ⁰ = Γ⁺ on both
sides. If k = 0, none does, so Γ⁰ = ∅ on both sides. No matching is chosen here.

**Step 5: a perfect matching of B⁰** [`hasPM_nonisolated`, `hasPM_of_biregular`]. If k = 0, B⁰ is empty. If
k > 0, B⁰ is a k-regular bipartite graph on Γ⁺_y(x) × Γ⁺_x(y). Double counting gives |L| = |R|, and for any
S ⊆ L we get |S|·k ≤ |N(S)|·k, so Hall's theorem gives a perfect matching.

**Step 6: B¹** [`B1_full_regular`, `key1`, `key1'`].
- If k > 0, then Γ⁺ ∖ Γ⁰ = ∅ on both sides, so Γ¹ = ∅.
- If k = 0, then Γ⁺ ∖ Γ⁰ = Γ⁺. For outward u, exactly a_{d+1} neighbours w of y satisfy d(u,w) = d+1. None is
  inward (Step 2 puts those at distance d), and none is same-level (Step 0). So all are outward, and B¹ on the
  full outward layers is a_{d+1}-regular from both sides. Step 5's lemma then gives the perfect matching (empty
  if a_{d+1} = 0).

**Step 7: degrees.** d_x = d_y = b_0 [`degree_eq`]. With Steps 0, 5 and 6 this gives tameness in the Lemma 5.2 form.

**Step 8: covering condition.** A mixed pair needs an endpoint in Γ* (Lemma 3.3(iv)), and both Γ* are empty, so
the condition is vacuous. Minimum vertex covers of B⁻¹ and B¹ exist by finiteness [`exists_minVC`]. This is
Remark 5.4(b) of the paper. Hence G is strongly tame at (x,y). ∎

**Diameter** [`plus_empty_of_diameter`]. If d is the diameter, both outward layers are empty, so k plays no role
and B⁰ and B¹ are empty.

**Bipartite corollary** [`walk_parity`, `a_eq_zero_of_bipartite`, `stronglyTame_of_bipartite`]. A proper
2-colouring alternates along walks. If w ~ y and d(x,w) = d(x,y), the two geodesic walks x→y and x→w→y have
lengths of different parity but join the same pair of colours, a contradiction. So a_d = 0 for every d.

# 4. What this does not cover: a_d > 0 (evidence, not proof)

For a_d > 0, Step 3 becomes: #{outward w : d(u,w) = d} = c_{d+1} − c_d − corr(u), where
corr(u) = #{w ∈ Γ*_x(y) : d(u,w) = d}. Similar corrections appear in B⁻¹ and B¹.

Over the DistanceRegular.org DT catalogue (`search/prof_all.log`): 221 classes with a_d > 0, in 102 graphs, all
tame.
- 174 classes: every block degree is constant on the full layers, so B⁻¹, B⁰ and B¹ are biregular and the proof
  above goes through verbatim (Γ⁰ all-or-nothing, and so on). 155 of these are single-cell: Γ*, Γ⁺ on both sides
  are single cells of the distance-coloured equitable refinement of N(x) ∪ N(y). That is a combinatorial proxy
  for G_{xy} being transitive on those layers.
- 47 classes: degrees vary. They include g22 (36), the Doro graph (68), Brouwer–Haemers (81), the two
  176-vertex SRGs, Delsarte (243), M23 (253), halved/folded 10-cube, alternating forms (1024), Conway 1408,
  dodecad 1288, half dual polar D5,5(2), and many affine rank-3 graphs (169, 361, 529 Peisert-type, 625, 841,
  961, 2401).
  - In several of these the refinement splits Γ* into singletons. Since refinement cells are unions of G_{xy}
    orbits, G_{xy} then fixes Γ* pointwise (e.g. the Peisert-type graph on 529 vertices, adjacent pairs).
  - So neither "H transitive on the outer layers" nor biregularity explains tameness in general.
- Spectral Hall test (`search/spec.log`). If S violates Hall in a block with minimum positive degree δ, then
  T = R ∖ N(S) has |S|, |T| ≥ δ+1 and no distance-(d+i) edges to S. The expander mixing lemma for the
  distance-(d+i) graph then gives √(|S||T|) ≤ θ v / k. So δ + 1 > θ v / k certifies the matching. This holds for
  18 of the 51 varying blocks (dense affine rank-3 graphs, dodecad, Conway 1408), but not for the sparse
  sporadics, nor for 625/144, 841, 961/240, 2401/240, 2401/480. It is a certificate, not a parameter-only theorem,
  since δ is not determined by the intersection numbers.
