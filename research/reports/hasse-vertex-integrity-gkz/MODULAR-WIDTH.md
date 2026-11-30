# A single-last-marker transport for modular quotients

**Reconstruction theorem.** For an explicit n-element poset P, an exact deterministic
algorithm counts its linear extensions in f(k) n^O(1) bit time,
where k is the modular width of its comparability graph (equivalently
its incomparability graph). The polynomial exponent is absolute. This is an independent quotient
algorithm for a conclusion already established in
[the existing modular-width report](../2026-11-29-hasse-vertex-cover-fpt/MODULAR-WIDTH.md);
that report also proves the stronger prime-quotient Hasse-cover bound,
which the simpler all-colors marker method here does not improve.
In particular this holds for recursively self-similar substitutions,
without any bound on Hasse-graph vertex integrity or on the sizes of
the substituted modules. No decomposition needs to be supplied for
the theorem. The runnable quotient/tree prototype consumes a directed
modular expression; it does not implement the graph decomposition.

[Habib and Möhring (1987)](https://doi.org/10.1016/0012-365X(87)90006-9)
gave polynomial time for any fixed decomposition diameter.
[Dien and Peschanski (2023)](https://doi.org/10.1109/SYNASC61333.2023.00015)
give the explicit XP bound O(n^(k+1)) in modular width, with a refinement
for BIT-width. [The 2026 modular-partitions preprint, Lemma 4.2 and Section 4](https://arxiv.org/html/2601.14482v1)
give the substitution-product identity and formulas for certain
quotient shapes. The previously filed FPT result removes k from the polynomial exponent
for arbitrary quotients. Neither route is a claim about BIT-width or
a claim of priority. The direct Google query could not be retrieved; public
indices and the named primary sources were checked on 2026-11-30 UTC.

## Counting the chain blowup of an arbitrary quotient

Let Q be a poset on k colors, with sizes m_i≥1. Replace each color i
by a chain of length m_i. A linear extension of the blowup is exactly
a word with m_i copies of each color i, subject to **all** copies of
i preceding **all** copies of j whenever i<j in Q. In a general
substitution, choose one internal linear extension per module and
then use the word to interleave them. This explains why the node
count is the word count times the product of the children's counts.

Enumerate the orders ell=(ell_1,…,ell_k) of the **last occurrence**
of each color. Only topological orders of Q can appear. For a fixed
order, reserve one copy of each color for its marker. There is a slot
g immediately before marker ell_g and after marker ell_(g−1), or
before all markers if g=1. There is no trailing slot, since after
the last marker every color is finished. If r_i is the marker rank
of color i, then i is allowed in slot g exactly when

```
     g ≤ r_i        and        r_j < g for every j < i in Q.
```

Indeed, its own last marker is still ahead, and all predecessors
have finished. Conversely independently filling each such slot
with allowed colors and including all required markers creates a
valid word: legality of the markers themselves follows from the
topological order. This construction is unique in both directions,
even when m_i=1 or a slot is empty. The occurrence/last-marker
reduction and exact slot endpoints are proved in
[LastEventWindows.lean](LastEventWindows.lean).

For each allowed cell (i,g) let a_ig be its occupancy. The margins
are sum_g a_ig=m_i−1. With u_g=sum_i a_ig, the number of words
for this table is the independent slot multinomial product

```
         W(a) = product_g u_g! / product_(i,g) a_ig!.
```

There is no m_i! for the chain blowup: the sequence of positions of a
color already fixes the order of that chain.

## Factorial-normalized transportation fibre

Fix a prime p>n=sum_i m_i. Wilson reflection gives
u_g! ≡ (−1)^(u_g+1)/(p−1−u_g)! mod p since u_g<p. Introduce
a slack s_g=p−1−u_g. Then the sum of W(a) for this last order is

```
     (−1)^n Z_A(b;1)  mod p,
     A_(i,g)=e_i+e_(k+g)       for allowed cells,
     A_slack,g=e_(k+g),
     b=(m_1−1,…,m_k−1,p−1,…,p−1),
     Z_A(b;1) = sum_(v≥0, Av=b) product_j 1/v_j!.
```

The sign is (−1)^(sum_g u_g+k)=(−1)^n, independent of all
occupancies and the marker order. Every relevant factorial has
argument below p, so the exact rational Z has denominator prime to p
after reduction; never evaluate a rational recurrence directly
modulo p without checking its pivots.

For each marker order, A has only O(k²) columns, at most 2k rows and
entries in {0,1}. It is normal: for any integral b in the column
cone, regard each color row as a supply and each slot row as a
capacity. A fractional solution ships the full color supply on
allowed edges, with slacks giving unused slot capacity. Integer
max-flow integrality gives an integral full-supply solution and
integral slacks. This proves saturation even relative to the ambient
integer lattice. Every color has its own-marker slot available since
ell is topological. Thus for the designated target an immediate
column path is available: place all m_i−1 copies in the own-marker
slot, fill the remaining capacity with gap slacks, and walk from
zero by these columns. The path has length k(p−1).

This configuration is pointed and homogeneous: the all-slot
functional equals one on every column. Use the exact
[transport lemma and rational implementation](SATURATION.md) at all
weights 1. With n distinct primes greater than n the CRT modulus is
greater than n!, the upper bound on any word count. A polynomial
prime cutoff suffices by prime density, and deterministic trial
division is enough in this value-based bound. Thus each quotient costs
f(k) n^O(1) exact bit time, with at most k! last orders. This does
not claim a polynomial bound in the binary bit lengths of the m_i
when a compressed input describes an exponentially large poset.

## Full graph decomposition, ranking and sampling

Compute the comparability graph (transitive closure if needed) and its
canonical graph modular decomposition by
[McConnell and Spinrad](https://doi.org/10.1016/S0012-365X(98)00319-7).
Parallel and series nodes of any arity use the ordinary multinomial
and product, respectively. At a prime node there are at most k
children. One representative per child induces exactly its quotient
comparability graph, so the original induced poset on representatives
provides a transitive quotient orientation. Orient the cross-module
relations uniformly according to that quotient, retaining the
induced order internally. This preserves the labelled comparability
graph, so it preserves the extension count by the
[Edelman–Hibi–Stanley comparability-invariance theorem, as used in Lemmas 4.3–4.4](https://arxiv.org/html/2601.14482v1).
It is not necessary to assume an arbitrary undirected module already
has uniform directions in the input.

Counting now proceeds bottom-up with at most O(n) quotient evaluations;
products and multinomials have O(n log n) bits. Comparability modular
width is hereditary under induced restrictions: restrict a substitution
tree to surviving vertices, remove empty children and collapse unary
nodes. Each retained prime-sized substitution uses an induced quotient
on at most k children, while series and parallel nodes remain degenerate.
So exact completion counts for each possible minimal next element are
FPT too. Disjoint consecutive count intervals in any fixed label order
give exact lexicographic ranking and unranking, and drawing a uniform
integer rank gives a uniform linear extension. All use the original
poset to choose allowed next elements, so they do not require mapping
an order under the auxiliary reorientation.

## Verification and limits

The [Python replay](modular-width.py) compares an independent prefix
ideal DP, exact slot-multinomial sums, two Wilson residues per test
(exact rational factorial fibres), and labelled substitution
against a separate element-mask enumerator. It also calls the actual
rational transport backend on small instances and the recursive tree
frontend. Run the test with `bash verify-modular-width.sh` under the
repository-pinned Lean/mathlib. To evaluate a supplied directed
expression, use `python3 modular-width.py --tree input.json`, where
leaves are the string `"leaf"` and internal records have a `kind`
of `series`, `parallel` or `quotient`, an ordered `children` list,
and for a quotient an `arcs` list of zero-based pairs (any DAG whose
closure is that quotient). The code is an exact prototype; it does
not claim a practically small f(k). Lean verifies the core positional
lemmas, not the entire graph-to-machine complexity theorem.
