# Exact quotient and linear stability for spectral near-extremal vertex-transitive graphs

Let G be finite, triangle-free and vertex-transitive, of order N.
Use k=7/50, Δ=k−q_min(G)/N, and the effective constant C from
[quantitative stability](HIGMAN-SIMS-STABILITY-RATE.md).
If Δ≤10⁻³²/C then N is divisible by 100 and G has an exact
automorphism-invariant partition into 100 equal classes. Its
quotient (adjacency between classes means that an edge exists)
is Higman–Sims, and G is a spanning subgraph of the corresponding
balanced blowup T. If R=E(T)\E(G) is the deletion set, then

    Δ/4 ≤ |R|/N² ≤ (11/14)Δ.

Consequently a primitive vertex-transitive graph in the band
is exactly Higman–Sims. Moreover no triangle-free graph with
two commuting transitive groups of automorphisms belongs to this
band. In particular the effective uniform gap holds for *all*
finite Cayley graphs with conjugacy-invariant connection set,
including nonabelian groups with no nilpotence assumption.

The proof uses the published [7/50 certificate](https://arxiv.org/html/2610.14503v1)
through earlier results. It is not Lean-verified, independently
reviewed, or a proof of the full sparse-half conjecture. Here
“normal Cayley” means conjugacy-invariant connection set, not
the separate convention that a regular group is normal in the
automorphism group.

## 1. Correcting the approximate partition equivariantly

At Δ=0 use the exact equality classification. Otherwise use
the [unbalanced template and exact action](NILPOTENT-CAYLEY-SPECTRAL-GAP.md)
with ordered-pair error Z≤2000e, e=√(CΔ)≤10⁻¹⁶, and base
Higman–Sims. Let ℓ(x) be its class label. A vertex is good
if its row error is at most 1/1000, so the bad fraction is
at most b=1000Z. Write π_g for the already constructed
homomorphism from Aut(G) to Aut(Higman–Sims). If x and gx
are both good, ℓ(gx)=π_g ℓ(x).

For any vertex x choose an automorphism g with gx good, and set
ℓ*(x)=π_g⁻¹ℓ(gx). This is independent of the choice: if hx
is good as well, hg⁻¹ takes the good vertex gx to the good
vertex hx, so their labels are related by π_hg⁻¹. The new
label equals the old label at every good vertex. For any h,
choose g with ghx good and apply the definition to hx using g
and to x using gh. This gives ℓ*(hx)=π_hℓ*(x) for every x,
not just good vertices.

Each class is nonempty and the classes now have equal size
because the image of the transitive action is transitive. The
blowup T with the corrected labels is invariant under Aut(G)
and differs from G on ordered-pair fraction Z*≤Z+2b.
By transitivity the absolute row error is the same at each
vertex, hence is exactly Z*. Every pair of vertices in the
same or nonadjacent classes of T has at least 6N/100 common
neighbors in T. In G at least (6/100−2Z*)N remain, which is
strictly positive. An extra edge at such a pair would form
a triangle. Thus G can only delete edges of T. Every base
edge still occurs between its two classes: each vertex
loses at most Z*N< N/100 edges. This proves the exact
quotient assertion. A primitive action permits no nontrivial
classes, so then N=100. In that case the error bound makes
the deletion count zero.

## 2. Linear, rather than square-root, edit distance

The deletion graph R is regular, since G and T are regular.
Its valency is 2|R|/N, hence ||Q_R||=4|R|/N. The identity
Q_G=Q_T−Q_R gives Δ≤4|R|/N² by a variational lower bound
on q_min(G).

For the other side, the base adjacency matrix A_H of
Higman–Sims has eigenvalues 22,2,−8 and the −8 eigenspace
has dimension 22. Its orthogonal projector is
P=(10I−5A_H+J)/50. For each base edge xy the value
P_xx+P_yy+2P_xy=14/50. In the balanced blowup, corresponding
unit least eigenvectors are the base ones pulled back and
divided by √(N/100); the same projection-sum at a blowup
edge is 28/N. The least signless eigenvalue on this
22-dimensional lifted space is kN. Thus the sum of quadratic
forms of Q_R on an orthonormal basis of that space is exactly
28|R|/N, since an edge's signless quadratic energy is
(u(x)+u(y))². Testing the average of these 22 basis vectors
against Q_G yields

    q_min(G) ≤ kN − 28|R|/(22N).

Rearranging gives the stated upper bound on deletions.

## 3. No conjugacy-invariant Cayley realization in the band

Under π, two commuting transitive groups induce two
commuting transitive groups on the 100 base vertices.
Commuting transitive permutation groups are regular:
an element fixing a point fixes the entire orbit under the
other group. Identifying the positions with the first
regular group, its centralizer is the opposite regular
action, so the base graph would be Cayley with a
conjugacy-invariant generator set. These two commuting
actions exist on any Cayley graph with such a set, by left
and right translations.

Higman–Sims has no such realization. Suppose it were a normal
Cayley graph on a group H of order 100. By the Sylow counting
conditions H has a unique normal subgroup P of order 25
(number of Sylow 5-subgroups divides 4 and is 1 modulo 5).
The quotient H/P is an abelian group of order 4.
The graph has integral spectrum, so
[Godsil–Spiga's rationality theorem](https://arxiv.org/abs/1402.5494)
implies its conjugacy-invariant generator set is closed
under unit powers. In particular it contains no element of
odd order: a unit power of that element is its square,
which would produce a triangle. Hence the generator set
does not meet P.

The three nontrivial linear characters of H/P pull back to
adjacency eigenvectors with eigenvalues in {2,−8}. If H/P=C₄,
write a,b,a for the numbers of generators in residues 1,2,3.
Then 2a+b=22. The order-four character gives −b=−8, so
b=8 and a=7. The order-two character gives b−2a=−6,
impossible. If H/P=C₂², write a,b,c for the three nonzero
coset counts. The three character eigenvalues are
2a−22, 2b−22, 2c−22. Therefore every count belongs to
{7,12}. Their sum would be 21 modulo 5, not 22. This proves
the obstruction with no classification of order-100 groups.
The spectral gap follows by applying the two-action argument
to G in the hypothesized band.

Run `node check-hs-transitive-stability.mjs` for the exact
Hafner reconstruction, 10,000 projector identities, the
rank-22 and edge-energy checks, and the finite quotient-count
arithmetic. This does not verify the analytic stability
certificate in Lean.
