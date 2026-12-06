# First-position odds control comparisons of two minimal elements

**Theorem.** Let P be any finite poset, and v,u distinct minimal elements. Write A=e(P+v<u), B=e(P+u<v), f=e(P-v), g=e(P-u), where e denotes the number of linear extensions. Then

$$Bf\le 2Ag,\qquad Ag\le 2Bf.$$

In particular, if f≥g, then Pr(v<u)≥1/3. If f=g, the two minima are a balanced pair. **No bound on width, height, number of minima, or ambient order is needed.** The full 1/3–2/3 conjecture is not established.

A stronger result: let n=|P|, D=e(P−{v,u}), and C=e(P/{v,u}), where the contracted vertex is minimal and its strict successors are the union of the original strict successors. Then

$$nfC\le 2(n-1)DA,\qquad (n-1)DA\le nfC,$$

and the analogous inequalities for B,g. The odds comparison follows by multiplication and cancellation of the positive common factors.

## 1. An elementary finite-box correlation lemma

Let G be all order-preserving maps into an integer grid with coordinate-specific lower and upper bounds. For an extra coordinatewise lower bound a, write G_a for its intersection with G; for an upper bound d, use G^d. There are injections

* G_a × G_b → (G_a ∩ G_b) × G;
* (G_a ∩ G^d) × G → G_a × G^d.

These are principal-box instances of the FKG/four-functions inequalities, but here is a direct proof with no association theorem required. For a pair x,y of feasible maps put l_i=min(x_i,y_i), h_i=max(x_i,y_i). Connect i,j whenever i<_P j and h_i>l_j, treating edges as undirected. Each edge forces the orientations x_i<y_i and x_j<y_j to agree; opposite signs or an equality at either end would violate monotonicity of at least one map. Orientations are constant on a connected component. Swapping the two coordinate values on any union of components preserves feasibility: a comparable pair with different swap flags cannot be a conflict edge, so either cross choice obeys its order inequality. Individual box bounds are preserved by coordinatewise swaps.

For the first injection, swap every component containing a coordinate j where l_j<b_j. Such a coordinate forces y_j>x_j, so every coordinate of that component has the same orientation. A coordinate requiring the larger value for the a-bound forces the opposite orientation and cannot be in a swapped component. The new first map meets both lower bounds; the second is feasible. For the second injection start with x meeting both a,d, y arbitrary. Swap every component containing a coordinate j where h_j>d_j; such a coordinate forces x_j<y_j. No coordinate requiring the larger value for a can be in a swapped component. The new first map meets a and the new second meets d. In either case flags depend only on l,h and the fixed threshold vector, so applying the same transformation recovers the original pair. This proves injectivity, even on empty feasible boxes.

Consequently two lower-bound events are positively correlated; a lower-bound and upper-bound event are negatively correlated. Summing the former inequality over threshold levels also proves nonnegative covariance between nonnegative integer-valued functions whose upper-level events are coordinatewise lower bounds.

## 2. Exact finite-grid wedge factorization

Use labels 0,1,…,q on P. For fixed labels x,y of v,u, let F(x,y) count all choices of remaining labels respecting the order, set F to zero outside this square. Put

$$D_q=F(0,0),\quad f_q=\sum_{t=0}^q F(0,t),\quad g_q=\sum_{t=0}^q F(t,0),\quad C_q=\sum_{s=0}^q F(s,s),$$
$$A_q=\sum_{s,t=0}^qF(s,s+t),\qquad B_q=\sum_{s,t=0}^qF(s+t,s).$$

These count weak order maps on the deletion, first facet, other facet, contraction, and two augmented posets, respectively. The diagonal is counted in both weak wedges; it is lower degree in the limiting comparison.

**Upper bound:** For s+t≤q, translate the remaining labels by −s+q. All coordinates in the translated box for F(s,s) lie in [q−s,2q−s]; successors of either mark are at least q. The extra condition for F(s,s+t) is the same upward event E (all successors of u at least q+t). Compare with the box for F(0,0), namely [q,2q] with the same successor lower bounds. Use the common larger box H=[q−s,2q] with those bounds and all exterior order relations. The first box is H restricted by decreasing J (all coordinates at most 2q−s). The second is H restricted by increasing K (all coordinates at least q). Both boxes and H are nonempty. By section 1,

$$\frac{|H\cap E\cap J|}{|H\cap J|}\le \frac{|H\cap E|}{|H|}\le\frac{|H\cap E\cap K|}{|H\cap K|}.$$

The extreme ratios are F(s,s+t)/F(s,s) and F(0,t)/D_q. When s+t>q the corresponding upper inequality is trivial. Thus D_q F(s,s+t)≤F(s,s)F(0,t). Sum over s,t to obtain D_q A_q≤C_q f_q. Reverse the marks for B_q. This is the translated-box monotonicity underlying the earlier [head-probability report](HeadProbability.md), now applied to the two-mark split and with an elementary constructive correlation proof.

**Lower bound:** Fix an exterior map z on P−{v,u}. Let a(z),b(z) be the smallest successor-label cap for v,u, respectively (cap q if there is no successor), and m=min(a,b). There are b+1 choices with v=0, m+1 choices with equal marks, and

$$w=(m+1)(b+1)-m(m+1)/2$$

choices with v≤u. As m≤b, 2w≥(b+1)(m+1). The threshold events for b+1 and m+1 are coordinatewise lower bounds on the exterior box: all relevant successor coordinates must meet a threshold. Summing positive correlation from section 1 over both thresholds gives

$$D_q\sum_z (b(z)+1)(m(z)+1)\ge (\sum_z(b(z)+1))(\sum_z(m(z)+1))=f_q C_q.$$

Sum the pointwise bound for w to obtain 2D_q A_q≥f_q C_q. Reverse the marks for the other wedge. These are exact finite-grid inequalities for every nonnegative integer q.

## 3. Return to uniform linear extensions

For an r-element poset Q the number of weak maps into 0,…,q is

$$e(Q)\binom{q+1}{r}+O_Q((q+1)^{r-1}).$$

For injective maps choose r distinct labels and a linear extension. Those choices specify exactly one map. Noninjective maps are bounded by binom(r,2)(q+1)^(r−1) via a union bound over equal-coordinate pairs. The empty poset has count 1. Hence the leading coefficient in degree r is e(Q)/r! (including r=0). Apply this to D_q A_q≤C_q f_q and its lower counterpart and compare degree 2n−2 coefficients. Multiplying by n!(n−2)! gives the stated bounds because n!(n−2)!/((n−1)!)²=n/(n−1). Reversing the marks proves the other half. Positivity of the extension counts is standard for finite posets because the minima are incomparable.

Now Bf≤2Ag and f≥g>0 imply B≤2A, i.e. A/(A+B)≥1/3. If f=g, both wedges have mass at least one third. This is a result for arbitrary finite posets with two **marked** minima, not a restriction to exactly two minima.

## 4. Reduction for the full conjecture

Choose any minimum v maximizing e(P−v), equivalently the probability of appearing first. Then either there is a balanced comparison incident to v, or Pr(v<z)>2/3 for every element z≠v: if comparable, the probability is 1; otherwise choose a minimal u≤_P z (necessarily u≠v). The theorem gives Pr(v<u)≥1/3; absence of an incident balance forces it strictly above 2/3, and monotonicity transfers the bound to z. In a hypothetical no-balance poset the first-position counts of **all** minima are pairwise distinct and their descending order agrees with their pairwise majority directions. In particular the first-position maximizer is unique.

This reduces a most-likely-minimum deletion route to a vertex strongly preceding every other vertex. It does not prove that deleting it preserves a balanced comparison. Indeed individual deletion witnesses need not survive under the strong condition: on labels 0,1,2,3,4 take 0<2<3 and 0<4, with 1 isolated. There are 15 extensions, 12 begin with 0, 3 with 1; Pr(0<1)=12/15. After deleting 0 there are 12 extensions, 8 with 1<3; in the original poset 11/15 have 1<3. So that deletion witness goes from 2/3 to 11/15, although other pairs are balanced. The open task is to show at least one witness survives when there is no incident balance (or obtain another global argument), not every witness.

The constant cannot be strengthened to 1/2. For a limiting test let P be the parallel sum of a chain of length m and an antichain of r points followed by a chain of length r(m−1). There are n=m(r+1) vertices. The chain head v and each antichain vertex u have equal first probability 1/(r+1). The rank of u in its own component is uniform on 1,…,r; the binary shuffle gives

$$\Pr(v<u)=1-\frac{\sum_{j=1}^r\binom{n-j}{m}}{r\binom{n}{m}}=1-\frac{\binom{n}{m+1}-\binom{n-r}{m+1}}{r\binom{n}{m}}.$$

Taking r→∞ first gives 1−(m/(m+1))(1−(1−1/m)^(m+1)); then m→∞ gives 1/e. Thus a universal bound for tied/most-likely minima is at most 1/e. No claim that 1/3 is sharp is made.

## Verification and scope

* [MinimalFacetOdds.lean](MinimalFacetOdds.lean): Lean 4.36 kernel checks the conflict-component orientation lemma, both explicit swap involutions, preservation of feasibility and thresholds, injections into the exact indicated finite Cartesian-product enumerations and cardinality consequences, finite sum exchange, summed positive and negative correlation inequalities, triangle bound, shifted-box cross multiplication, leading-coefficient arithmetic, odds conversion, and literal five-element deletion obstruction. No sorry, native_decide, or extra axioms; the general lemmas use only ordinary Lean axioms as printed, and the finite fixture is axiom-free. Global identification of the exterior and facet enumerations with weak order maps, pointwise triangle identity and order-map leading-term count are written combinatorial arguments, not yet assembled end-to-end in Lean.
* [minimal-facet-odds-replay.cjs](minimal-facet-odds-replay.cjs): 3,250 deterministic random transitively closed posets of orders 2–14; 13,582 minimum-pair checks via exact BigInt subset DP, all four facet inequalities and both odds bounds. Tests the limiting shuffle family separately.
* [minimal-facet-grid-replay.cjs](minimal-facet-grid-replay.cjs): 500 arbitrary box instances, 72,642 positive and 52,187 negative injection input pairs, all tested for membership, inversion and no collisions. 300 grid instances, 12,938 shifted-wedge pointwise inequalities, 279,339 literal maps, full grid count and both wedges independently replayed.
* Literature: [Aires–Kahn, Balancing Extensions in Posets of Large Width](https://arxiv.org/abs/2509.11549), [Aires–Chan–Pak–Panova, Breaking the infinite barrier in the 1/3–2/3 conjecture](https://arxiv.org/abs/2609.30888), [Chan–Pak survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf), [Karlin–Rinott 1980, MTP2](https://doi.org/10.1016/0047-259X(80)90065-2). Public search indexes checked 2026-12-06 for first-position probabilities, minimal-pair comparisons, positive association / order polytope and the exact statement. [Left to Solve](https://lefttosolve.com/p/Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3) is the motivating open problem. Actual Google browser access was unavailable (native pipe missing), so no priority claim. The full finite-poset conjecture remains open.

Reproduction from this directory: lean MinimalFacetOdds.lean; node minimal-facet-odds-replay.cjs; node minimal-facet-grid-replay.cjs.


## 5. Even a half-probability witness need not survive strong-minimum deletion

There is an exact 11-element counterexample to the tempting stronger assertion that every half-probability comparison after deletion survives if v precedes every other element with probability >2/3. Let Q be the disjoint parallel sum of two copies of A_2 followed by a chain C_3 (two incomparable roots below a three-element chain). Let P add v below all five vertices in the first copy, incomparable to the second copy. Then v is the unique first-position maximizer: 1,008 of the 1,848 full extensions begin with v, and 420 with each of the two other minima. By the shuffle formula, each root in the second copy precedes v with probability 588/1848=7/22<1/3, so v precedes **every** other vertex with probability >2/3. Compare a specific first-copy root x and its second-copy counterpart y. In Q the comparison is exactly 504/1008=1/2 by component symmetry; in P it is 609/1848=29/88<1/3. Both counts are checked by literal shuffle enumeration in Lean (axiom-free), and independent BigInt subset DP. This destroys an exact-half witness, not the existence of a balanced pair: each pair of twin roots within a component still has comparison probability 1/2.

An unbounded family has the same behavior. Take both copies A_r followed by a chain C_(a−r), each of size a, and add v below the first copy. Choose a specified root per copy, with independent uniform internal positions i,j in 1,…,r. The first copy has size a+1, so the first root now has position i+1 and v has position 1. In a uniformly random binary shuffle of the components, for generic positions I,J the probability that the I-th first-copy element precedes the J-th second-copy element is

$$H_a(I,J)=\frac{\sum_{h=I}^{I+J-1}\binom{I+J-1}{h}\binom{2a+2-I-J}{a+1-h}}{\binom{2a+1}{a+1}}.$$

Therefore the risk of a given second-copy root preceding v is the mean of 1−H_a(1,j), while the marked comparison is the mean of H_a(i+1,j). At r=2,a=5 and a=6 the exact risk/comparison are 7/22,29/88 and 17/52,371/1144, all strictly below one third. At r=3, as a→∞ a fixed finite shuffle prefix tends to independent fair binary choices, giving risk (1/2+1/4+1/8)/3=7/24 and comparison 190/576=95/288, again strictly below one third. Thus for all sufficiently large a this is a strongly preceding minimum with a destroyed half-witness. The first-position probabilities of v and the other roots are (a+1)/(2a+1) and a/[r(2a+1)], respectively. This obstruction is structural, not finite-order noise. [Exact replay](exact-half-deletion-replay.cjs) tests both small examples and r=3 at a=100,1000. A successful deletion approach must retain **some** comparison and exploit interplay between multiple possible witnesses rather than require preservation of an arbitrary exact-half witness.


## Follow-up: uniform near ties and live Google

[NearTieMinima.md](NearTieMinima.md) strengthens the one-sided bound to a strict inequality for first-count ratio at least 1999/2000 and establishes strictly balanced near ties. Live Google was successfully accessed on 2026-12-06 after the earlier local-browser failure; the follow-up records the exact public search terms and relevant primary papers by Chan–Pak and Aires–Kahn. No novelty/priority or full conjecture-resolution claim.
