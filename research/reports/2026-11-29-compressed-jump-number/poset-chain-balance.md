# Exact balance on a binary-length chain with labelled exceptions

This supplement uses the compressed counting approach in the [chain-spine report](poset-spine-modulator-count.md) to optimize balance. It does not assert that a $1/3$–$2/3$ pair exists in every input. The [blocking-ideals method](https://arxiv.org/abs/2501.11073v1) gives prior context for counting positional comparisons, not a baseline claim in this compressed model.

## Statement and model

The input is a chain $c_1<\cdots<c_N$ of binary-encoded length $N\ge0$, a set $X$ of $k$ explicit labelled singleton exceptions, a list of directed precedence edges between them, and gap intervals $0\le L_x\le U_x\le N$. A gap $g$ is the slot after exactly $g$ chain labels. Requiring $x$ in $[L_x,U_x]$ means requiring it after the prefix of length $L_x$ and before the suffix starting at $U_x+1$. We assume the original data describe a poset; the counting routine also accepts an inconsistent restriction or an empty interval and returns zero legal orders.

Under the uniform distribution on linear extensions, define a pair's score as the smaller of its two ordering probabilities. The algorithm returns the maximum score exactly as an integer ratio, and a maximizing incomparable pair when one exists. If no such pair exists, it returns zero with no witness. It uses $2^k\operatorname{poly}(k,1+\log(N+1))$ bit operations. It does not expand the chain. A chain label in a witness is given by its binary rank.

## Exact counting oracle

Each order is exactly an exception order that respects the exception edges, equipped with a nondecreasing sequence of allowed gap indices. Sort breakpoints $\{0,N+1\}\cup\{L_x,U_x+1:x\in X\}$. Consecutive distinct breakpoints give at most $2k+1$ nonempty bands of consecutive gaps with constant eligibility.

For each exception subset $S$, find the number $e(S)$ of orders respecting edges induced on $S$. Start with $e(\varnothing)=1$ and sum $e(S\setminus\{x\})$ over $x$ with no incoming edge from $S$. Independently mark the ideals of the full exception edge relation by testing the incoming constraints for every member.

Each band with $m$ gaps has a transition from emitted subset $A$ to $B\supseteq A$ if both are ideals and $S=B\setminus A$ is eligible throughout. Its weight is

$$
e(S)\binom{m+|S|-1}{|S|}.
$$

Ideal conditions guarantee that no new label requires a predecessor outside $B$, and no earlier label requires a predecessor outside $A$. Choose an internal order of $S$ and a weakly increasing list of gap indices for it; the latter is the sorted list of a multiset of size $|S|$ from $m$ gaps. This is a bijection with the band's marked placement. Concatenate placements and insert the fixed chain at gap boundaries, starting at $\varnothing$ and ending at $X$. A forced comparison may add a cycle, in which case there is no legal full schedule and the oracle returns zero. There is no need to close edges transitively after forcing a comparison: respecting the raw edges implies respecting their consequences.

Each band has at most $3^k$ direct transitions. To accelerate, define $W(S)$ as the displayed weight if $S$ is eligible, otherwise zero. The next array before filtering by ideal is the disjoint subset convolution of the previous array with $W$. The [ranked subset convolution of Björklund et al.](https://arxiv.org/abs/cs/0611101) uses $O(k^2 2^k)$ ring operations per band. At each subset, form ranked zeta transforms of the two arrays and multiply the rank polynomials. Invert the zeta transform coefficient by coefficient, then read the coefficient of degree equal to the subset size. Inversion keeps pairs with exactly that union, and their total rank equals its size exactly when they are disjoint.

Any order count is bounded by the number of unconstrained shuffles with the fixed chain order, $(N+k)!/N!\le(N+k+1)^k$. The same bound applies to prefix counts and band weights for at most $k$ labels and at most $N+1$ gaps. Each band binomial uses at most $k$ multiply/exact-divide steps on binary integers, without large factorials. Intermediate signed transform values introduce at most $2^{O(k)}\operatorname{poly}(k)$ terms of products of such integers per band, so remain polynomial in $k$ and $1+\log(N+1)$ in bit length. Sorting, all subset preprocessing, arithmetic, and output handling fit the stated bit bound.

## Best comparison without enumerating chain labels

Let $E>0$ be the total. Score numerator for a comparison counted $M$ times is $\min(M,E-M)$, with denominator $E$.

- For two exceptions, count after forcing one orientation by a new edge.
- For two chain labels, score zero.
- For exception $x$ versus $c_j$, count with $U_x$ replaced by $\min(U_x,j-1)$, since $x<c_j$ in the linear extension iff its gap is below $j$.

For each $x$ the last count $M_x(j)$ is monotone nondecreasing. Add sentinels $M_x(0)=0$, $M_x(N+1)=E$. Binary-search the first $h$ with $2M_x(h)\ge E$. Below $h$ the score numerator is $M_x(j)$, increasing weakly; from $h$ onward it is $E-M_x(j)$, decreasing weakly. It suffices to check the real ranks among $h-1,h$. This covers odd totals, plateaus, empty chains, and endpoint crossings.

There are $O(k^2+k(1+\log(N+1)))$ oracle calls. Every comparable pair has score zero, and every incomparable pair has positive score since adding either orientation is acyclic and permits at least one extension. Compare three times the best numerator with $E$ for the inclusive or strict $1/3$ threshold.

## Reproduction and formal scope

- Run `node poset-chain-balance-replay.js`. Cross-checks 63,001 fast band updates against direct transitions. Also compares 960 fixtures with independent expanded enumeration, 11,618 pair marginals, and 572 witnesses. Checks three closed-form binary-length examples above $10^{120}$ and a forced cycle. The JavaScript replay uses small bitmask tables, not arbitrary-width implementation.
- Run `lake env lean poset-chain-balance-audit.lean` in the repository's mathlib environment. The kernel checks the monotone crossing and exact count of weakly increasing gap lists, including the sorted-list equivalence. It does not certify the entire program, DP, or runtime. The source prints the axioms for both checked theorems.

No general $1/3$–$2/3$ existence claim or novelty assertion is made.
