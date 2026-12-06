# Large-image slope minus two

**Theorem.** Let \(M\) be a finite abelian group and \(T\) an automorphism. In the affine strip with left-to-right level steps \(0,1,-2\) and fiber actions \(I,I,Tb+v_e\), write \(a_i=|(T^i-I)M|\). If
\[
8/a_1<1,\qquad 3/a_1+1/a_2<1,
\]
there is a simple 16- or 32-cycle. The proof holds with arbitrary offsets. The maximum same-shore level span is 9, so the result also applies to marked cyclic period \(N>9\) with a possible affine wrap. Relabeling the first two matchings and negating levels gives the slope-three version. In particular \(a_1,a_2\ge9\) suffices.

## Proof and replay

Start an alternating matching word at some left level \(e\) and a variable fiber point \(b\). A prefix has value \(T^s b+C\), where \(s\) is the signed number of affine-matching steps and \(C\) is a Laurent combination of the offsets \(v_e\). The exact independent evaluator uses signed suffix powers. A word supplied at a node returns to its same shore and integer level, has net \(s=0\), and its endpoint lamp is in the known relation lattice. It therefore closes for every \(b\).

If two distinct same-shore, same-level prefixes have equal exponent, whether they collide is independent of \(b\). Every such potential collision gets a child, whose lattice adds the corresponding raw difference shifted by \(T^{-2},T^{-1},I,T,T^2\). This is sound since powers of \(T\) preserve zero. Growth is strict; all finite nodes and links are checked by exact integer Hermite normal form. The initial lattice is empty.

For unequal exponents \(t,t+r\), normalize their coincidence by applying \(T^{-t}\) to the linear equation. This gives \((T^r-I)b=T^{-t}(C_{\rm low}-C_{\rm high})\). All candidates use only \(r=1,2\) for these pairs. After deduplicating symbolic right sides, the largest profiles in the componentwise order are \((8,0)\) and \((3,1)\), counting the gap-1 and gap-2 equations. Each nonempty equation has a single kernel-coset of solutions, occupying fraction \(1/a_r\). Thus when no equal-exponent collision occurs, the given strict union bound leaves a point \(b\) with no collision, and the word gives a simple cycle. Otherwise follow an equal-exponent child. Strict growth and a finite verified chart rule out following children indefinitely.

The literal chart has 1,199 nodes, 959 with 16-words and 240 with 32-words. Run **python3 check.py -2 chart.json** with Python 3 and SymPy 1.14.0. The checker reconstructs all prefix states, compares exact lattice containments, checks every link, verifies the 9-span bound and recomputes the two mixed profiles. Every required integer level on the same shore is distinct from its other displayed levels in a cyclic quotient of period \(N>9\); no identity wrap is assumed.

For any remaining finite model with no such cycle, either $| (T-I)M |\le8$ or $T^2=I$. Indeed if $a_1\ge9$, failure of the second strict inequality forces $a_2=1$. For a small image $K=(T-I)M$ of size at most 8, the [norm-image table](../order-reduction/ORDERS.txt) bounds the order of $T$ by one of the periods 1 through 8. This is a reduction of the remaining cases, not their resolution.

This is a scoped computer-assisted theorem with an exact replay; not an end-to-end Lean verification or a resolution of the general Erdős–Gyárfás conjecture.
