# A finite-order reduction for slope-zero affine strips

**Reduction.** In the finite-fiber slope-zero strip, assume that some three consecutive levels contain no simple 4-, 8-, 16- or 32-cycle. Then the common linear part \(T\) satisfies \(T^d=I\) for at least one of these 17 integers:
\[
19,22,23,25,26,27,28,30,32,33,34,36,39,40,42,45,48.
\]
These are candidate exponents, not exact possible orders or unresolved graph cases. Each actual order divides a member of the list and is at most 48. Thus the arbitrary finite-\(T\) slope-zero problem for these length bounds reduces to finitely many periodic affine charts. The reduction does not solve those charts.

## Small-image alternative

Write \(I_j=(T^j-I)M\) and \(a_j=|I_j|\) for \(j=1,2,3\). The [large-image theorem](../large-images/README.md) gives
\[
16/a_1+8/a_2+4/a_3\ge1.
\]
In particular \(s=\min(a_1,a_2,a_3)\le28\). The factorizations of \(T^2-I,T^3-I\) give \(I_2,I_3\le I_1\). The identity
\[
(T^3-I)-T(T^2-I)=T-I
\]
and \(T\)-invariance of both images imply \(I_1=I_2+I_3\). Thus \(a_2,a_3\) divide \(a_1\), and \(a_1\) divides \(a_2a_3\).

Take the least \(r\) with \(a_r=s\). If \(s\le12\), it suffices to allow every possible \(r\). For \(s>12\) the inequality above bounds \(a_1\) by \(\lfloor 16s/(s-12)\rfloor\), since \(8/a_2+4/a_3\le12/s\). The script checks every remaining divisor combination with exact integer arithmetic; this gives \(s\le28,20,16\) for \(r=1,2,3\), respectively, with the precise eligible pairs in the generated table.

## Norm image and bounded order

Let \(S=T^r\), \(K=(S-I)M\), and let \(U=S|_K\) have order \(q\). The subgroup \(K\) is invariant, and the identity
\[
S^q-I=(I+S+\cdots+S^{q-1})(S-I)
\]
gives image \(J=(I+U+\cdots+U^{q-1})K\). In particular \((S^q-I)M\subseteq K\). Since \(S^q\) is the identity on \(K\), the endomorphism \(N=S^q-I\) satisfies \(N^2=0\). Then \((I+N)^m=I+mN\). Taking \(m\) to be the additive exponent of \(J\) proves \(T^{r q m}=I\). Using the norm image \(J\), rather than replacing its exponent by the exponent of all of \(K\), gives a smaller list.

For each eligible \(s,r\), the script enumerates every abelian group \(K\) of order \(s\) up to isomorphism by partitions of the exponents of its prime powers. It sends each cyclic generator to every element satisfying its order relation, and retains exactly the bijective resulting maps. It computes automorphism orders by permutation cycles and the exponent of each norm image from the norm images of those generators. Finally it retains only exponents maximal for divisibility, since testing \(T^d=I\) also covers every order dividing \(d\).

If the target is exclusion of **all** dyadic cycles in the full strip, rather than cycles of length at most 32 in the window, one can also discard an image \(K\) that is a 2-group. The quotient \(M/K\) has \(T^r=I\), covered by the period-one, [period-three](../finite-periods/README.md), or involution cases, and the finite 2-group affine fiber lift proves a dyadic cycle in the original. In a wrapped strip, this additional implication requires that the coordinate-identification linear parts preserve \(K\). The shorter conditional list in the output must not be used for the length-32 version.

## Replay and limits

Run **python3 enumerate_periods.py** and compare the complete text with **ORDERS.txt**. The only dependencies for the enumeration are the Python standard library. **UnipotentOrder.lean** checks the square-zero iterate identity under the existing Lean 4.27/Mathlib pin. Neither the finite enumeration nor the general graph reduction is formalized end-to-end in Lean. This is a reduction of the remaining slope-zero problem, not a solution of the Erdős–Gyárfás conjecture.
