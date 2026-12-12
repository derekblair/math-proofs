# The finite slope-zero affine strip theorem

**Theorem.** Let \(M\) be a finite abelian group, let \(T\) be any automorphism, and let \(v_0,v_1,v_2\) be arbitrary. Take three consecutive levels of a two-shore strip with fiber \(M\), and with left-to-right matchings
\[
(e,b)\mapsto(e,b),\qquad (e,b)\mapsto(e+1,b),\qquad
(e,b)\mapsto(e,Tb+v_e).
\]
The bridges in the middle formula are kept only between consecutive levels. Suppose the matching endpoints are distinct. Then the three levels contain a simple cycle of power-of-two length, at most \(32|M_2|\), where \(M_2\) is the 2-primary subgroup. In particular for odd \(|M|\) there is a simple 4-, 8-, 16- or 32-cycle. There is no assumption on the order of \(T\) or on relations among the three offsets.

This applies also to wrapped strips when the three integer-coordinate levels are distinct. In the metabelian Schreier model it covers the marked cyclic quotient slope \(0\), and slope \(1\) after subtracting one from the right-shore level and negating both level coordinates. The three-level window is measured in those normalized coordinates. It does not apply to all slopes or to general cubic graphs.

## Reduction to odd order

The characteristic subgroup \(M_2\) is preserved by \(T\). Quotient each fiber by \(M_2\). If the quotient has distinct matching endpoints, apply the odd-order theorem there. Every prefix of a quotient cycle lifts to a bijection between the corresponding \(M_2\)-fibers; its return map is an affine permutation of such a fiber.

An affine permutation \(G\) of a finite abelian 2-group has an orbit of power-of-two length. Write its order as \(2^a u\) with \(u\) odd and average any \(u\)-step orbit of \(G^{2^a}\). Multiplication by \(u\) is invertible on the 2-group, and affine maps preserve the average, so this point is fixed by \(G^{2^a}\). Its exact \(G\)-period is a power of two at most \(|M_2|\). Lifting around that exact orbit gives a simple cycle: different positions within a lap have different projected vertices, and a collision at the same position in two laps would contradict the injectivity of the prefix transport or the exact return period.

If the quotient has a parallel pair, take the alternating two-edge word along its two distinct labels. The same affine return argument gives a cycle. Period one would make the two edges parallel in the original graph and is excluded. Otherwise its two prefix positions lie on different shores, which is enough for the same simplicity argument.

## Small-image reduction at odd order

For odd \(|M|\), suppose the three levels have no such cycle of length at most 32. Put \(I_j=(T^j-I)M\), \(a_j=|I_j|\). The [large-image theorem](../large-images/README.md) gives \(16/a_1+8/a_2+4/a_3\ge1\). As in the [bounded-order reduction](../order-reduction/README.md), \(a_2,a_3\mid a_1\), \(a_1\mid a_2 a_3\), and \(s=\min a_j\le28\). Take the least \(r\in\{1,2,3\}\) attaining \(s\) and put \(K=I_r\).

Write \(Q=T|_K\), \(U=Q^r\), \(q=\operatorname{ord}(U)\), and \(m\) for the additive exponent of the image of \(I+U+\cdots+U^{q-1}\). The same norm-image proof gives \(T^{rqm}=I\) and \((T^{rq}-I)^2=0\). Enumerate all odd abelian \(K\) of order at most 28 by cyclic primary factors. Enumerate all automorphisms \(Q\), not just arbitrary apparent \(r\)th powers \(U\). Computing their exact powers and norms gives the recorded 178 tuples on 18 group types in **SMALL-CASES.txt**. The checked cases with period dividing one of 1 through 8 or square-zero power through 5 are dispatched by the [period charts](../finite-periods/README.md) and [square-zero charts](../square-zero/README.md). The residual table contains precisely the other cases used below.

### Elementary square-zero cases

If \(K\) is cyclic of order 25 and \(Q\) has order 10 or 20, its reduction modulo 5 has order 2 or 4, respectively, because the kernel of this reduction on the unit group has order 5. Thus \(Q-I\) is invertible on \(K\), and \((Q^p-I)^2=0\) for \(p=2\) or 4, respectively. On \(K=C_5^2\), the same orders force a Jordan block with repeated eigenvalue of order 2 or 4. Indeed the factor 5 in its order forces nonsemisimplicity, so the repeated eigenvalue is in \(\mathbf F_5\); its order must supply the remaining factor. Thus \(Q-I\) is invertible and the same square-zero powers hold. Since these rows have \(r=1\), the retraction below splits off \(K\), with \(T=I\) on the complement.

If \(K=C_{27}\), \(r=1\), and \(Q\) has order 9, then \(Q\equiv1\pmod3\). The map \((T^3-I)^2\) has evaluated action on \((T-I)M=K\) given by \((Q-I)(I+Q+Q^2)^2\), which is zero modulo 27. If \(Q\) has order 18, then \(Q\equiv-1\pmod3\), so \(Q-I\) is invertible and \(M\) splits into \(K\) and a \(T\)-fixed complement. The map \(Q^2-I\) is divisible by 3 on \(K\), so \((T^2-I)^3=0\) on \(M\).

### Two other cubic-nilpotent cases

If \(r=2\), \(K=C_9\), and \(U=Q^2\) has order 3, then \(U-I\) is multiplication by a multiple of 3 on \(K\). Its square kills \(K\), so \((T^2-I)^3=0\) on \(M\).

If \(r=1\), \(K=C_3\times C_9\), \(Q\) has order 6 and its norm image has exponent 3, split \(K\) by the involution \(Q^3\). These are direct summands because 2 is invertible. The negative summand has \(Q-I\) invertible. Neither summand can be zero: if all of \(K\) is positive, the order divides 3; if all of \(K\) is negative, the norm vanishes by invertibility of \(Q-I\). Thus the two summands have orders 3 and 9, and each is cyclic, as \(K\) has exponent 9. Split off the negative summand from \(M\) by the retraction below. There \(Q^2\) has order dividing 3, so \((Q^2-I)^3=0\) on the cyclic 3-group. On the complement, \(T-I\) maps into the positive summand, on which \(Q-I\) has square zero (it is zero or a multiple of 3). Therefore \((T^2-I)^3=0\) on the entire fiber.

All three cubic-nilpotent cases use the [odd cubic chart](../odd-cube/README.md).

### The moving summand

For the other rows, write \(K=J\oplus F\), with \(T\)-invariant summands, \((T^r-I)|_J\) invertible and \(T^r=I\) on \(F\). The retraction
\[
\rho=\big((T^r-I)|_J\big)^{-1}\pi_J(T^r-I):M\longrightarrow J
\]
is \(T\)-equivariant and restricts to the identity on \(J\). Therefore \(M=J\oplus B\) for \(B=\ker\rho\). If \(F=0\), then \(T_B^r=I\); otherwise \((T_B^r-I)B\subseteq F\), so \((T_B^r-I)^2=0\).

The field interpretation of the remaining table is as follows.

- For the cyclic prime rows, \(J=K=\mathbf F_p\) and \(Q\) has the listed scalar order; that order does not divide \(r\).
- For \(K=C_3^3\) with \(Q\) of order 13 or 26, an order-13 eigenvalue has degree 3 over \(\mathbf F_3\) (the order of 3 modulo 13 is 3). Thus the representation is an irreducible field line over \(\mathbf F_{27}\), on which \(Q\) acts as a scalar. For order 26 one can use \(Q^2\) to obtain the field; \(Q\) commutes with it.
- For \(K=C_5^2\) with \(Q\) of order 12 or 24, semisimplicity and the fact that reducible eigenvalues have orders dividing 4 show it is a field line over \(\mathbf F_{25}\).
- For \(K=C_3^2\) with \(Q\) of order 4 or 8, the same argument gives a field line over \(\mathbf F_9\).
- For \(K=C_3^3\), \(Q\) of order 8 and \(m=3\), there is an irreducible two-dimensional order-8 summand \(J=\mathbf F_9\) and a one-dimensional fixed summand \(F=C_3\). In fact 3 has order 2 modulo 8 and the action is semisimple; the remaining line must be fixed, as its norm would be zero at eigenvalue \(-1\) instead of giving \(m=3\). Here \(r=1\), so \(B\) has square-zero power 1 and therefore also square-zero power 3.
- For \(r=3\), \(K=C_3^2\), \(Q^2=I\), \(\operatorname{ord}(Q)=2\), and norm exponent 3, the two eigenlines are \(+1\) and \(-1\). If \(K=C_3\times C_5\) and \(Q\) is the order-two action in the table, a nontrivial norm means again that one summand is fixed and one is negated. The moving summand \(J\) is then \(\mathbf F_3\) or \(\mathbf F_5\) with action \(-I\); the complement has square-zero power 3.
- For \(r=3\), \(K=C_5\) and \(Q\) of order 4, take \(J=\mathbf F_5\). For \(K=C_3\times C_5\), \(r=3\) and \(Q\) of order 4, its \(C_5\) factor has primitive multiplier 2 or 3. If \(Q=I\) on \(C_3\), use \(J=\mathbf F_5\) and \(B\) has square-zero power 3. Otherwise \(Q=-I\) on \(C_3\); take \(J=K=\mathbb Z/15\), with multiplier 2 or 8, and \(B\) has period 3.

## Finite witnesses on the moving coordinates

On the \(J\)-coordinate, choose the lower-level affine fixed point as origin, which exists since \(Q-I\) is invertible on \(J\). Thus the three offsets on \(J\) are \((0,x,y)\). When both differences vanish, taking the common fixed coordinate reduces to \(B\), covered by the earlier charts. At each level a fixed point on \(J\) exists even when offsets are not constant; in particular a coincident pair of matching endpoints on \(B\) would contradict distinctness on the full fiber.

Otherwise normalize \((x,y)\) to \((1,y)\) or \((0,1)\) by multiplication by a nonzero scalar on a field, or use these representatives independently in each nonzero component for \(\mathbb Z/15\). For 2,120 such configurations the package gives a word and a starting point on \(J\) making all 32 pre-return vertices distinct. Each of the seven words has net affine exponent zero and zero endpoint lamp coefficients in the unrestricted Laurent module, hence closes for every starting point in the full fiber. Its simple projection makes the lift simple.

For the eight remaining \(\mathbb Z/15\) configurations, both offset differences are zero on the \(C_5\) component. Restrict its common fixed coordinate; the other coordinate is \(C_3\) with action \(-I\) together with \(B\) of period 3. The resulting strip has period 6, already covered.

For all other configurations not handled by simple projected words, the 50 split charts (575 nodes in total) use \(J=\mathbf F_3,\mathbf F_5\), or \(\mathbf F_9\) and \((T_B^3-I)^2=0\). The exact \(J\)-coordinate is part of each candidate; the chosen \(B\)-coordinate at its start is zero. This requires checking closure on \(J\) and closure modulo the inherited \(B\) lattice; a collision branch is needed only for equal \(J\)-vertices with the same shore and level. The child adds the six \(T_B\)-shifts of the corresponding vanishing coefficient relation. If instead an orbit leaf forces \(S_m(T_B)v_{B,e}\) into the image of \(T_B^m-I\) for dyadic \(m\le16\), choose that point of \(B\) and a fixed point of the affine matching on \(J\) at the level. The two-color cycle has twice its exact orbit period; period one is excluded by distinctness. Everything here uses finite integer lattices, not checked floating-point approximations.

## Replay and scope

Run **bash replay.sh** with Python 3 and SymPy 1.14.0. This re-enumerates every small-image parameter tuple, checks the seven universal word identities and every finite projected witness, replays all split-chart nodes with an independent signed-suffix matrix evaluator and column-HNF membership, and compares the exact manifests. The companion chart proofs are separately replayable at their linked sources. The optional axiom-free Lean **FieldWitnesses.lean** independently checks 22 specific finite scalar witnesses over the 23- and 27-element fields. The theorem combines the larger finite certificates with the written group and graph reductions; it is not fully formalized in Lean. This is the full finite slope-zero strip case within three distinct levels, not a proof of the general Erdős–Gyárfás conjecture.
