# Odd-order affine strips with \((T^2-I)^3=0\)

**Lemma.** In the slope-zero strip of three consecutive distinct levels, let the common fiber \(M\) be a finite abelian group of odd order and the local maps be \(b\mapsto Tb+v_e\). Assume all three matching endpoints at each vertex are distinct. If \((T^2-I)^3=0\), the window contains a simple dyadic cycle of length at most 32.

Let \(N=T^2-I\). Use six slots for each level, representing \(N^gT^jv_e\) for \(g=0,1,2\), \(j=0,1\). The formula
\[
(I+N)^q=I+qN+\tfrac12q(q-1)N^2
\]
holds for every integer \(q\), including negative \(q\) because the inverse is \(I-N+N^2\). It gives an exact action of powers of \(T\) on the slots. The checker instead constructs the integer matrix \(A\) of \(T\) on the slots, verifies \(\det A=\pm1\) and \((A^2-I)^3=0\), and recomputes the prefix values by integer matrix suffix powers.

At a candidate node the word closes at the same shore and level, and its endpoint coefficient lies in the current relation lattice. If the walk is not simple, at least one distinct same-shore, same-level prefix pair coincides. The corresponding child adds that coefficient difference and its first five \(T\)-translates. The child then 2-saturates the lattice: whenever twice a coefficient vector is a known relation, so is the vector, because multiplication by 2 is injective on \(M\).

For exact saturation, reduce the columns of an integer Hermite basis modulo 2 and find a nonzero dependence. Add half of the corresponding integral sum of columns. This gives a strict lattice enlargement of the same rank; it preserves the rational span and divides the finite index inside its lattice of all integer points. Repeat until the mod-2 columns are independent. This is precisely saturation at 2: if \(2v\) lies in the lattice, reducing its expression in the basis modulo 2 forces all coefficients even, so \(v\) already lies in the lattice. The generator carries bit-level dependence provenance; the checker uses an independent finite-field nullspace. Every collision child grows strictly, and every accessed node must have the recorded lattice.

A commuting leaf verifies both adjacent \((T-I)(v_{e+1}-v_e)=0\), and the [commuting-triple lemma](../commuting-triple/README.md) applies. An augmentation leaf sends each \(T^jv_e\) to \(v_e\) and each \(N^gT^jv_e\) with \(g>0\) to zero, using the coinvariants \(M/(T-I)M\). In this finite odd-order quotient it may 2-saturate again. A vanishing \(v_e\) there means \(v_e\in(I-T)M\), so the affine local matching has a fixed point and the required distinctness fails. No inference requires inverting 2 in an even-order group.

**Replay.** Run **bash replay.sh** using Python 3 and SymPy 1.14.0. It regenerates the 1,232-node chart in a fresh directory, independently checks every node, and compares the exact digest. Neither the graph arguments nor this chart are fully formalized in Lean.
