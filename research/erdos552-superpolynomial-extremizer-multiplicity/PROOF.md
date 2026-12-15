# Superpolynomially many extremal C4-free graphs at exact punctured orders

Write (N_Q=Q^2+Q+1) and (M_Q=Q(Q+1)^2/2). Let (a\ge4) be a fixed power of two, (Q=a^{3^L}), and (m=\log_2 Q). For sufficiently large (L), there are at least

\[
 B(m,L)=\frac1m\sum_{j=0}^{m-1}(2^{\gcd(m,j)}-1)^{L-1}
 \ \ge\ \frac{(Q-1)^{L-1}}{m}
\]

pairwise nonisomorphic extremal C4-free graphs on (N_Q-1) vertices, and at least (3B(m,L)) on (N_Q-2) vertices. The exact edge counts are (M_Q-Q) and (M_Q-2Q), respectively. In both cases the multiplicity lower bound is (\exp((1/(2\log 3)+o(1))\log n\log\log n)) along these sequences, with natural logarithms in this asymptotic. The same leading bound holds for the fixed-offset, growing-puncture and recursively punctured sequences specified below. These are lower bounds on the number of isomorphism classes, not a classification of all maximizers.

## Many polarity hosts with a common subplane

Let (F_i\) be the standard subfield of order (a^{3^{L-i}}) for (0\le i\le L), inside (F=F_0). Use [Kantor's commutative presemifield construction](https://pages.uoregon.edu/kantor/PAPERS/commutativeREV.pdf), formula (4.2), with

\[
 f(z)=\sum_{i=1}^{L}\operatorname{Tr}_{F/F_i}(\zeta_i z),\qquad
 x*y=xy+(xf(y)+yf(x))^2.
\]

Set (\zeta_1=1) and let every other (\zeta_i) range over (F^\times). The total extension degree is odd, so Theorem 4.3 gives a commutative presemifield. Theorem 4.4 characterizes isomorphism of the resulting affine planes. Its common-final-subfield alternative applies, since the final subfield is the same (F_L\) of size at least four for every coefficient tuple; the first extension degree may therefore be three. Fixing the first coefficient at one forces the common scalar factor to be one. Thus the remaining coefficient tuples are equivalent exactly under a simultaneous automorphism of (F). Frobenius to power (j) fixes (2^{\gcd(m,j)}-1) nonzero field elements; Burnside's lemma gives the displayed (B(m,L)). In particular this counts affine plane types, not just distinct coordinatizations.

Kantor's Theorem 4.7 makes these planes non-Desarguesian for (Q>8). Their projective completions are also pairwise nonisomorphic: the [translation line of a finite non-Desarguesian translation plane is unique](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/a/6463/files/2017/08/planar-1vircig.pdf#page=12), so a projective isomorphism would restrict to an affine one. The family of semifield planes is Kantor's. The new transfer concerns multiplicities at the stated exact punctured graph orders.

For an affine point \((u,v)\), take polar line \(y=u*x+v\), while a slope direction \(m_\infty\) has polar \(x=m\), and the vertical direction \(\infty\) has polar the line at infinity. This point-line correspondence is a bijection and has symmetric incidence by commutativity. For affine points the absolute condition is \(u*u=u^2=0\); among the directions only \(\infty\) is absolute. The absolute points form the completed line \(x=0\), with nucleus \((0,0)\), the pole of that line. This gives an orthogonal polarity and its usual C4-free simple graph with \(M_Q\) edges.

For \(x,y\) in \(F_L\), every trace term is \(F_L\)-linear in its argument, so \(xf(y)+yf(x)=0\) and the product there is ordinary multiplication. More generally, for a field \(K\) in the chain, terms whose trace target contains \(K\) vanish in this bracket when \(x,y\in K\); all other terms have values in \(K\). The product therefore restricts. Its division maps are bijective on the finite subfield because they are injective on the whole field and map the subfield into itself. The corresponding affine grids and direction points are standard subplanes and are invariant under the coordinate polarity. In particular every host has the same classical final subplane.

## Transfer to graph extremizers

At \(N_Q-1\) delete any absolute point, losing \(Q\) edges. The [Firke–Kosek–Nash–Williford bound](https://arxiv.org/abs/1201.4912) gives exactness for powers of two. The retained graph determines its host. Recover the retained absolute loops: a nonabsolute other than the nucleus lies in \(Q/2\) incident triangles before the deletion, and the deleted point destroys at most one; the remaining triangle-free vertices form the star of the retained absolutes and nucleus. In the symmetric retained incidence matrix \(A\), the pairs without a common retained line form a clique on the retained trace of the omitted polar line and isolates elsewhere. This determines the missing incidence column \(X\). At any row \(i\) with \(X_i=1\), the mixed incidence-square identity determines the missing self-incidence as \(1-(AX)_i\). Thus an isomorphism of retained graphs recovers an isomorphism of the full polarities, and different projective plane types stay different.

At \(N_Q-2\), the [exact two-deletion theorem](../erdos552-exact-two-point-deletion/PROOF.md) gives the extremal count \(M_Q-2Q\). In each host choose one pair of each of the three types: two absolutes, an absolute and the nucleus, or an absolute and a neighboring nonabsolute other than the nucleus. Each removes exactly \(2Q\) edges. The third type exists because the polar of a nonabsolute other than the nucleus intersects the absolute line in exactly one point. By [unique polarity completion](../erdos552-unique-polarity-completion/COMPLETION.md), the host and the marked missing pair are intrinsic, so the three types are distinct and the host count multiplies by at least three. This need not exhaust the deletion orbits in a nonclassical host.

The same host count transfers to the [exact nested-puncture construction](../erdos552-nested-punctured-subplane/PROOF.md). For fixed sufficiently large \(a\) a power of four, delete the whole standard order-\(a\) subplane, or all of it except an optimal \(s\)-set in its common order-four subplane for each \(1\le s\le21\). The classical final subplane is shared by all hosts, so the same edge optimum is attained. The outer recognition inequalities hold for large \(L\), and unique outer completion suffices to distinguish the hosts. For a growing example take \(b=4^L\), \(a=b^{65}\) and keep its whole order-\(b\) subplane. The thresholds hold because the inner gap is 65 and the outer gap is \(3^L\). The edge count is exactly the one in the nested-puncture theorem.

The [recursive exact family](../erdos552-trace-tower-extremizer-multiplicity/PROOF.md) also allows the same leading multiplicity. Use a fixed sufficiently large bottom field and replace the degree-65 step at every recognized layer by degree 81, still above the same exponent-64 thresholds. Refine each step into four degree-three steps for the coefficient chain. Every recognized intermediate subplane is invariant by the trace restriction argument above. The recursive exact edge count therefore applies to all the resulting hosts; only the first outer completion is needed to distinguish them. If the recursion has \(2h\) layers followed by its bottom field, the refined chain has \(4(2h+1)\) steps and attains the same logarithmic coefficient as the fixed-\(a\) family. This is a variant of the recursive orders, not an asserted bound for every earlier exponent-65 instance.

Finally, \(n\sim Q^2\) and \(L=(\log\log Q-\log\log a)/\log 3\). For fixed \(a\) the subtracted term is constant, and for \(a=b^{65}\), \(b=4^L\), it is \(O(\log L)\). Hence the lower bound on \(\log B(m,L)\) has the stated leading coefficient in \(\log n\log\log n\). The refined recursive chain has the same relation between its length and \(\log\log Q\).

## Exact control and scope

Run `node verify.cjs`. The control checks 14,601 normalized coefficient orbits by literal Frobenius over the degree-18 field, checks eighty products on the common order-four subfield, and checks bijectivity of fifteen slope maps. The asymptotic count follows from Kantor's classification and exact polarity graph completion, not by enumerating the large graphs. No publication-priority claim, formal Lean verification, or solution for the broader Ramsey question is made.
