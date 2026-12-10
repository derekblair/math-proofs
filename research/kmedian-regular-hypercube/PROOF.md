# Proof

Answers Problem 5.1 posed by Yan, Xie, Huang and Xu (arXiv:2612.06800, 4 Dec 2026). Medico vertices and
k-median graphs are due to Hellmuth and Thekkumpadan Puthiyaveedu (arXiv:2304.06453).

G is finite, connected and r-regular, and μ is a medico vertex. Write ρ(v) = d(μ,v), L_i = {ρ = i}. D(v) is the set
of neighbours with ρ = ρ(v) − 1, and U(v) the set with ρ = ρ(v) + 1. Write d(v) = |D(v)| and u(v) = |U(v)|. The atoms
are A = L_1 = N(μ), so |A| = r. The label of v is φ(v) = {a ∈ A : a ∈ I(μ,v)}. Lemma names in brackets refer to
`KMed.lean`.

**S0 (no intra-layer edges)** [`layer_adj`]. Suppose u ~ v with ρ(u) = ρ(v). Then u, v ≠ μ, I(u,v) = {u,v}, and
neither endpoint lies in the other's interval from μ. So I(μ,u,v) = ∅, a contradiction. Hence every edge joins
consecutive layers, d(v) + u(v) = r [`card_D_add_U`], and d(u,v) ≡ ρ(u) + ρ(v) (mod 2) [`dist_parity`].

**S1** [`P`, `U_inter_unique`]. Let u ≠ v be in the same layer with a common neighbour. Then d(u,v) = 2 and
I(μ,u,v) = D(u) ∩ D(v), so |D(u) ∩ D(v)| = 1. Two same-layer vertices have at most one common up-neighbour: two of
them would share the two down-neighbours u and v.

**S2 (E)** [`E`]. Count ordered same-layer pairs with a common up-neighbour, and those with a common down-neighbour.
By S1 these number Σ d(d−1) and Σ u(u−1) respectively. Since d + u = r and Σ d = Σ u, the two counts are equal. By
S1 the first set is contained in the second, so the sets are equal.

**S3 (\*\*)** [`star`]. For every y: Σ_{z∈U(y)} (d(z) − 1) = Σ_{x∈D(y)} (u(x) − 1). Both sides count the b ≠ y in
y's layer that share a neighbour with y, partitioned by the unique common up-neighbour and by the unique common
down-neighbour respectively.

**S4 (Lemma Z)** [`lemmaZ`]. If ρ(v) ≥ 2 then d(v) ≥ 2. Otherwise take such a v with d(v) = 1 and ρ(v) maximal, and
let D(v) = {y}. Then y has a down-neighbour and the up-neighbour v, so r ≥ 2 and u(y) ≤ r − 1. Hence (\*\*) at v sums
to at most r − 2 over r − 1 terms, so some t ∈ U(v) has d(t) = 1, which contradicts maximality.

**S5 (induction)** [`Good`, `good_one`, `good_succ`]. Let Good(i) say the following for all vertices at levels ≤ i:

* |φ(v)| = ρ(v) and d(v) = ρ(v);
* φ is injective on each layer;
* every S ⊆ A with |S| ≤ i equals φ(v) for some v with ρ(v) = |S|;
* if ρ(x) + 1 = ρ(y) and φ(x) ⊆ φ(y), then x ~ y.

Good(1) is immediate. Assume Good(i) with i ≥ 1, and let z ∈ L_{i+1}.

* **Key step** [`key`]. Let q ∈ L_i, and let x_1 ≠ x_2 ∈ L_{i−1} both be adjacent to q with d(z,x_j) = 2. Then
  z ~ q. Indeed d(z,q) ≤ 3 is odd, and if it were 3, both x_j would be medians of (μ,z,q).
* **Lower bound** [`pairlab`, `Qlemma`, `dlow`]. By S4, z has two down-neighbours y ≠ y'. By S1 they have a common
  down-neighbour x. Put C = φ(x) (size i − 1) and W = φ(y) ∪ φ(y'). By injectivity, |W| = i + 1. For a ∈ C, take
  q realising W − a, x_1 realising φ(y) − a and x_2 realising φ(y') − a. The key step puts q in D(z). This gives
  i + 1 distinct down-neighbours y, y', q_a (a ∈ C), all labelled by subsets of W. So d(z) ≥ i + 1.
* **Exactness** [`dexact`]. Take y ∈ D(z). By Good(i), (\*\*) at y reads Σ_{z'∈U(y)} (d(z') − 1) = i(r − i), with
  |U(y)| = r − i and every term ≥ i. Hence d(z) = i + 1. The down-neighbours of z are therefore exactly the vertices
  found above, and φ(z) = W has size i + 1 [`labz`].
* **Adjacency** [`adjup`]. Since φ is injective on D(z) and maps it into the (i+1) i-subsets of φ(z), every y_0 ∈ L_i
  with φ(y_0) ⊆ φ(z) is a down-neighbour of z.
* **Injectivity** [`injup`]. If φ(z) = φ(z'), the two down-neighbours of z are also down-neighbours of z', so z = z'
  by S1.
* **Realisation** [`realup`]. For S = T + c with T = φ(y), y ∈ L_i, the map z ↦ φ(z) is injective on U(y) (of size
  r − i), into the r − i sets T + e with e ∈ A ∖ T. So it is onto, and some z has φ(z) = S.

**S6** [`adj_iff`, `main`]. So φ : V → 2^A is a bijection, and u ~ v iff |φ(u) Δ φ(v)| = 1. Hence G ≅ Q_r.
