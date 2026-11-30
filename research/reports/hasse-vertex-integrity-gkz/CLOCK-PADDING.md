# Rank-window extension counting reduces to width+1 ordinary counting

**Theorem.** Counting linear extensions of a finite poset with
an arbitrary inclusive rank interval on **every** labelled
vertex is polynomial-time Turing reducible to ordinary exact
linear-extension counting on posets of width at most w+1,
where w is the original poset width. The reverse reduction is
immediate. Thus exact rank windows, even linearly many of them,
are equivalent to unconstrained counting for the unresolved
fixed-parameter status of the width parameter. This is a
reduction, not a width-FPT algorithm or hardness resolution.

More generally, split an ordered list of distinguishable sites
into consecutive blocks of given unary capacities c_g, allow
each vertex in an inclusive interval of blocks, and count
injective assignments that respect the poset's order in the
**full list of sites**, with unused sites permitted. This count
has the same width+1 reduction. Vertices related by the poset
may occupy different sites of the same block; this does not
count strictly precedence-constrained parallel schedules whose
times would have to differ.

[The original width question is explicit in §5 of Eiben et al.](https://eprints.whiterose.ac.uk/id/eprint/146315/8/Eiben2019_Article_CountingLinearExtensionsParame.pdf).
Their hardness reduction with the **cover-graph treewidth**
parameter uses prime cancellation and many petals; the
poset-width issue is different. This modular padding is an
oracle reduction for arbitrary rank windows using one additional
chain and no other elements. Neither the prior hardness result
nor our earlier FPT results for Hasse vertex integrity or
modular width settle it. No priority is asserted.

## Construction

Let n be the number of ordinary vertices. Choose prime p larger
than both n and every capacity. Make one new chain with
markers s_0<s_1<…<s_m. Between successive markers in block g
put a filler chain of f_g=p−1−c_g elements. All markers and
fillers together form one chain, even when a filler is empty.
Force every ordinary vertex whose allowed block interval is
[l,r] between the opening marker for block l and the closing
marker for block r. Apart from these endpoints the original
relations are unmodified, and impose no other constraints.
If this directed construction contains a cycle, the constrained
count is zero (any feasible assignment would induce a linear
extension, even with the fillers). Otherwise use its
transitive closure as the oracle poset. Every antichain has at
most one chain vertex and at most w original vertices.

Remove all fillers from a linear extension, retaining the marker
positions and the total order of ordinary vertices in each gap.
For any such reduced order let u_g be the number of vertices
assigned to gap g. Its exact number of filler interleavings
is the independent product

```
               ∏_g binom(f_g+u_g,u_g).
```

There are no cross-block filler constraints beyond the chain
and the fixed markers; endpoints restrict only block membership.

## Modular reflection

For u<p and f+c+1=p, factorial cancellation in F_p gives

```
           binom(f+u,u) ≡ (-1)^u binom(c,u)  (mod p).
```

For instance the ascending numerator product starts at f+1,
which is congruent to −c, so it is the signed falling factorial
from c. When u>c the product includes p and both sides vanish.
The equality is kernel-checked in
[ClockBinomial.lean](ClockBinomial.lean).

The sign of the product is the *same* (−1)^n for every
reduced order. At capacity c_g, the binomial factor counts
exactly the ways to select u_g occupied distinguishable
sites and then put the already ordered ordinary vertices
into them. Consequently the padded extension count multiplied
by (−1)^n recovers the desired count mod p. With n blocks
of capacity one this imposes exactly one vertex per block,
so rank windows are exact, not merely monotone placement.

There are at most S^n feasible assignments if S=∑c_g,
and S is unary by hypothesis. Deterministic prime enumeration
in a polynomial range supplies enough primes p>max(n,max c_g)
to beat this bound by CRT. The constructed poset has
n+1+∑_g (p−c_g) vertices, polynomial in the original input.
This proves the stated exact Turing reduction with an
absolute polynomial exponent and only one additional width.

The extension count with windows also yields joint fixed ranks
or rank marginals by assigning singleton windows and summing
over unconditioned possibilities as required. Lexicographic
ranking, unranking and exact uniform sampling in the windowed
class use next-vertex count intervals with prescribed prefix
positions, still querying the same width+1 oracle. They require
no assumption that ordinary unconstrained rank statistics on
arbitrary bounded-width posets are fixed-parameter tractable.

## Verification

[The replay](clock-padding.py) compares a literal labelled-site
placement DP to a separate padded-poset DP over the original
ideal and the added chain index. It verifies 192 independently
generated targets, 384 prime residues, and 128 complete CRT
recoveries, including zero-capacity blocks, infeasible instances,
and one-site rank windows. Lean verifies the signed binomial
identity; the full oracle construction and complexity theorem
are a written proof, not end-to-end formalized. Replay with
`bash verify-clock-padding.sh`.
