# Bounded private-neighbour budget gives a bounded-width auxiliary strip

Let F be a nonempty finite simple 2-degenerate graph on n vertices
and m edges. Write k for any upper bound on its final degree deficiency
Φ(F)=Σ_v max(4−deg_F(v),0), and s=2n−m. For a reverse 2-degeneracy
order (each vertex has ≤2 earlier neighbors), the edge cutwidth of this
specific order is at most 2k−2s. At most 2k−s positions fail to
have both exactly two earlier and exactly two later neighbors. Thus
when n>2k−s the order contains a consecutive such interval of length
at least ceil((n−(2k−s))/(2k−s+1)). This is a statement about the
forward orientation of the full ordered auxiliary graph: interval
vertices can have edges to boundary stubs outside the interval.

For a prefix F_i, adding a vertex with d≤2 earlier neighbors adds
4−d deficiency at that vertex and decreases previous deficiency by at
most d. Therefore Φ(F_i) is nondecreasing and never exceeds k. Write
Ψ(F)=Σ_v max(deg_F(v)−4,0). The handshake identity gives
Φ(F)−Ψ(F)=4n−2m=2s, so Ψ(F)≤k−2s. At prefix cut i the number of
crossing edges is Σ_{v in F_i}(deg_F(v)−deg_{F_i}(v)), at most
Φ(F_i)+Ψ(F)≤2k−2s. In the whole graph the number of degrees
different from four is at most Φ(F)+Ψ(F)≤2k−2s. The number of
vertices with fewer than two earlier neighbors is at most
Σ(2−d_i)=s. Remove the union of these bad positions. The remainder
is at most 2k−s+1 intervals; the longest obeys the given bound.

## Exact C4-free improvement in the small seed

For a 2-degenerate simple graph with n≥2 the trivial estimate is
m≤2n−3. If the graph has no C4 and n≥6, in fact m≤2n−5. In any
reverse 2-degeneracy order, if the first six vertices had ≥8 edges
then the first four would have ≥4, and the first five ≥6. A graph
on four vertices with ≥5 edges contains C4; the C4-free four-edge
possibility is a triangle with a pendant edge. A fifth vertex with
two earlier neighbors can use only a pair with no common neighbor to
avoid C4. The only such pair is the pendant vertex and its neighbor.
Thus the first five are two triangles with one common center.
Every distinct pair in that graph already has a common neighbor, so
the sixth vertex has at most one earlier neighbor. The first six
therefore have at most seven edges, a contradiction. Adding at most
two per vertex gives the stated bound at every larger n.

## Scoped application to Erdős–Gyárfás

In the auxiliary graph M of [Ducoffe–Dumitru, Lemmas 3.2 and 3.5](https://arxiv.org/html/2609.28594v1), a high vertex subset A has
no cubic vertices with three neighbors in A. Each cubic vertex
with two neighbors in A gives one edge of F=M[A]. A cubic vertex
with one neighbor in A is a private incidence. If k is the number
of such vertices, then k=Σ_{v∈A}(deg_G(v)−deg_F(v)), so Φ(F)≤k.
For |A|≥6 the above C4-free bound gives k≥10 and width at most
2k−10. This does not show k grows. In particular neither a dyadic
cycle forced in a hypothetical infinite strip nor a contradiction
to the original conjecture is asserted.

An interactive Gemini Neon discussion suggested the deficiency
potential; the sharper bad-position count and this exact replay
were checked independently. The published doubling reduction and
its hypotheses remain prior work.

Run python3 verify.py for exact small graph and sampled prefix
controls. Lean 4.27.0 checks the separate numerical implications
in Budget.lean, not the full graph-theoretic reduction.
