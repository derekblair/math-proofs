# Full jump-count histograms by Hasse vertex integrity

**Draft extension.** The [vertex-integrity algorithm](README.md) computes the entire jump-count histogram of linear extensions in $f(k)n^{O(1)}$ bit time, where $k$ is the vertex integrity of the undirected cover graph. It also ranks, unranks and samples uniformly within any prescribed jump count. This is **not** a treewidth or feedback-vertex-set counting claim, and it does not count arbitrary binary-weight scores. The full generating-function and holonomic complexity proof is written, not verified end to end in Lean.

## 1. A generating function of required adjacent edges

Let $B(\pi)$ be the set of comparable adjacent pairs in a linear extension $\pi$, called bumps. Every bump is a cover because an intermediate element would have to occur between its endpoints. Define the binomial-moment polynomial
$$
M(u)=\sum_\pi (1+u)^{|B(\pi)|}
     =\sum_{S\subseteq E(H)}u^{|S|}\#\{\pi:S\subseteq B(\pi)\},
$$
where $H$ is the oriented Hasse graph. This exact identity holds by choosing an arbitrary subset of the actual bumps of each extension; the Lean module proves the finite polynomial identity and the coefficient form.

For a selected cover set $S$, reject if any vertex has selected outdegree or indegree greater than one. Otherwise the selected edges form directed paths including isolated vertices. If all selected edges are forced adjacencies, each path must appear as one consecutive ordered block. Contract those paths and keep all unselected cover inequalities between blocks. No unselected cover has its endpoints in a single block: a nonconsecutive forward edge would skip an intermediate element of the selected path, a backward edge contradicts acyclicity, and a consecutive edge is already selected. Consequently
$$
\#\{\pi:S\subseteq B(\pi)\}
= e(H/S),
$$
where $e$ counts orders of vertices respecting the displayed arcs and is zero for a directed cycle. A quotient order expands into exactly one original order with the prescribed blocks, with no internal factorial or order choice. Conversely every such order contracts uniquely. After recovering $M$, compute the bump histogram by $M(z-1)$ and reverse counts by $j\mapsto n-1-j$ for $n>0$. The empty poset has the single score zero.

## 2. Bound the number of components that meet selected anchor edges

Take a Hasse integrity witness $A$ of $s$ anchors leaving components of size at most $b$. Give every actual component one fixed canonical labelled representative, including all of its directed incidences to the individually named anchors. Equivalently choose once a deterministic isomorphism to the type, even when the component has symmetries. There are parameter-bounded many possible types.

Every selected cover between a residual component and an anchor occupies a unique incoming or outgoing anchor slot; there are at most $2s$ such slots. A component is *touched* if incident to at least one such selected edge. Order the touched occurrences by their first occupied anchor-direction slot in a fixed order. No two touched components can share this smallest slot, since a path selection uses it at most once. Enumerate parameter-only patterns giving:
- the types of the touched occurrences in this order;
- the selected anchor incidences and selected edges between anchors;
- all internal selected covers in those touched components.

For each pattern, insist that exactly the declared occurrences are touched and use the canonical ordering. Once a chosen type $T$ occurs $h_T$ times in its distinct slots, the number of ways to choose actual components for those slots is the falling factorial $(N_T)_{h_T}$, not a binomial coefficient. An actual $S$ uniquely determines its pattern and chosen component identities, and its internal edges translate uniquely through the fixed local isomorphisms. Conversely each assignment of distinct components to the specified slots gives a distinct labelled contribution. All these choices give identical volume polynomials. Subtract the used multiplicities once from the untouched pool.

Absorb the anchors and the touched copies into one core of size at most $s+2sb$. For a fixed core pattern, contract the selected paths within it after checking degree constraints. All selected covers involving a core anchor are already accounted for. An untouched component has no selected edge to the core; its choices are only its internal cover subsets. There are no cover edges between two original residual components. Thus after contractions every remaining component factor communicates with the core only through the old anchor incidences, now mapped to core blocks. Unselected internal edges can become redundant but it is safe to keep all of their order inequalities.

## 3. Bounded polynomial templates and the scalar factorial correction

For each compatible order of the contracted core blocks, condition on its ordered coordinates and gaps. For each untouched component $T$ and each allowable choice $S_T$ of its internal selected edges, contract its internal paths and compute the gap polynomial $F_{T,S_T}(g)$ by the same finite enumeration as for ordinary extension counting. If a gap assignment reverses any required arc, reject it, and if the within-gap graph is cyclic its local extension count is zero. Thus cycles in the full quotient automatically contribute zero volume. The polynomial for this component type is now
$$
G_T(u,g)=\sum_{S_T} u^{|S_T|}F_{T,S_T}(g).
$$
Its degree in $u$ and in the gap coordinates is parameter-bounded, and the coefficients are from a fixed finite rational repertoire determined by the core pattern, core order and type. Homogeneity in the gaps is not required, since different choices can leave different numbers of blocks.

Form the integral of the product of $G_T(u,g)^{N_T'}$ over the simplex of core gaps, with $N_T'$ the untouched multiplicities. Multiply by $u^{|S_{\rm core}|}$ and by the falling-factorial multiplier for this pattern. Sum over the bounded core patterns and core orders. For any given choice $S$, its quotient has $n-|S|$ vertices in total, so its volume is $e(H/S)/(n-|S|)!$. Therefore multiply each final coefficient of $u^j$ by **exactly** $(n-j)!$ to obtain the desired coefficient of $M(u)$. Mixing different block counts before taking that coefficient is valid and does not insert a wrong common factorial.

## 4. Uniform effective evaluation of a polynomial-valued integral

The base proof handles this without allowing the input size to enter operator generation. Treat the marker $u$ as an additional formal coefficient in the field $\mathbb Q(\beta_1,\ldots,\beta_T,u)$. After the stick-breaking substitution, all pencil polynomials have parameter-bounded rational coefficients and degrees both in $u$ and in the cube variables. Effective diagonal elimination as before gives a recurrence with polynomial guard coefficients in the sequence index, $\beta$ and $u$. These coefficient degrees are parameter-bounded.

Use the translated Kronecker curve on $\beta$ alone, with $z$ its new variable and with base exceeding the individual $\beta$ degrees in the leading coefficient. A nonzero guard **over $\mathbb Q[u]$** remains nonzero in $\mathbb Q[u,z]$: the same base encoding separates the monomials in the translated $\beta$ variables coefficientwise in $u$. A fixed initial range handles all indices whose guard is identically zero in both $\beta$ and $u$. For every other index, after the common output denominator from the main paper, the scaled coefficients of the integrated pencil are in $\mathbb Z[u,z]$ and satisfy the scaled recurrence. The original identity guarantees exact divisibility by the nonzero bivariate guard there. Compute using repeated leading-monomial exact division in a fixed monomial order. Such division is valid without dividing by a nonunit polynomial in a hidden coefficient field: the top integer coefficient divides at every step because the true quotient is integral. The remaining polynomial is the divisor times the uncomputed tail of that quotient.

The unknown quotients have individual degrees $O_k(n)$ in $u,z$, so they have $O_k(n^2)$ monomials. Coefficient bit lengths obey the same $O_k(n\log(n+2))$ bound by the total coefficient norm and the common factorial denominators. Guards have parameter-bounded degree in $u,z$. Thus the entire traversal is polynomial with fixed input exponent. Taking $z=0$ retains the complete polynomial in $u$. One can also take polynomially many $u$ evaluations with the nonsingular curve formalism precomputed over $\mathbb Q(\beta,u)$, but the bivariate variant requires no interpolation. Neither route runs a new parameter-precomputation on a polynomial of degree depending on $n$.

## 5. First-label conditioning and exact sampling by score

To prescribe first element $x$, add it to the original anchors from the start, increasing integrity by at most one. When processing a selected core path, reject if the path containing $x$ does not start at $x$. Require its contracted block to come first among the core anchors in the chosen order. Finally disallow residual blocks in gap 0 (the interval before that block); keep the same simplex measure, including that unused gap. Then, and only then, the literal expanded order starts at $x$. No other formula changes.

For a fixed prefix, the remaining poset is an upper filter and its Hasse graph is the induced restriction, so its integrity does not increase. For each next candidate, use the first-conditioned suffix histogram and add the possible bump between the previous prefix endpoint and the chosen candidate, determined in the original poset. Counts determine the exact size of each lexicographic branch at the target total bump count. Ranking and unranking therefore take only polynomially many exact calls, and an exactly uniform integer index produces an exactly uniform linear extension of the prescribed jump count.

## 6. Replays and proof status

The replays check the same exact histogram through literal orders, selected-path contraction, signed binomial inversion, first-label restrictions, and the grouped touched-core multiplicities. The grouped replay checks 282 histograms including 140 first-label profiles and 961 canonical patterns; independent replays check 408 further exact profiles and 3,021 first-label profiles. The marked cube fixture checks 157 exact nonmonic bivariate divisions with an intentionally singular target. The generic bivariate recurrence is a written consequence of the base diagonal mechanism, not an implemented whole algorithm. Lean verifies the finite moment polynomial identity and integer coefficient extraction; it does not verify the complete counting/runtime theorem. The source results on ordinary extension counts and general jump optimization concern different objectives; no firstness or unrestricted-case claim is made.

Indexed searches included covered-graph parameterizations, the recent polynomial-space optimization papers, and earlier jump-optimum or grid statistics papers. No directly matching indexed theorem was located. Live Google pages were not inspectable, and this is not a priority assertion.
