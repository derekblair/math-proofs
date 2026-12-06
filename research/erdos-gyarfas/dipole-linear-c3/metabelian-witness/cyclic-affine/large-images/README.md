# Three-level affine strips with large displacement images

**Theorem.** Let \(M\) be a finite abelian group, \(T\) one of its automorphisms, and \(v_0,v_1,v_2\) arbitrary elements. The two shores of each of three levels have fiber \(M\). There are the three usual matchings: identity at each level, bridges from left level \(e\) to right level \(e+1\), and the third map \((e,b)\mapsto(e,Tb+v_e)\) from left to right at each level. Suppose the matching endpoints are distinct. Put \(a_r=|(T^r-I)M|\). If
\[
\frac{16}{a_1}+\frac{8}{a_2}+\frac{4}{a_3}<1,
\]
these three levels contain a simple 16- or 32-cycle. The same proof works in a wrapped strip when the three lifted levels are distinct. An easy sufficient criterion is \(a_1,a_2,a_3\ge29\). No assumption of commutativity of the three affine maps is made.

## Distinguish equal and unequal affine exponents

On the selected levels write \(P(b)=Tb+v_0\), \(D_e=v_e-v_0\). The third matching at level \(e\) acts on the fiber by \(\tau_{D_e}P\). Its reverse acts by \(\tau_{-T^{-1}D_e}P^{-1}\). All other steps preserve the fiber value. A prefix of a word evaluated from a variable starting point \(b\) therefore has fiber value
\[
P^s(b)+C,
\]
where \(s\) is the signed number of third-matching steps, and \(C\) is an integer Laurent combination of \(D_1,D_2\). On a forward third-matching step \(C\) changes to \(TC+D_e\), and on a reverse step to \(T^{-1}(C-D_e)\). An equal-exponent collision of two prefixes is independent of \(b\) and is exactly the vanishing of the difference of their formal lamp expressions. An unequal-exponent collision of two same-shore, same-level prefixes asks that \(b\) solve an affine equation with linear part \(T^s-T^t\). Its solution set is empty or a coset of that kernel, and thus occupies at most \(1/a_{|s-t|}\) of \(M\).

A word whose formal endpoint returns to level and shore, has \(s=0\), and has \(C=0\) in \(M\), closes for every \(b\). When there are no equal-exponent collisions, a union bound over the remaining prefix pairs then proves that some choice of \(b\) gives a simple cycle. Only two distinct prefixes before the last step, on the same shore and level, can collide.

For two exponents \(s=t+r\) and \(t\), normalize their equation by applying \(T^{-t}\):
\[
P^r(b)-b = T^{-t}(C_{\rm low}-C_{\rm high}).
\]
Different prefix pairs with the same \(r\) and the same formal right-hand side are a single event. The checker counts distinct symbolic normalized right-hand sides; evaluation can only merge more.

## Force the resonant branch

First apply the explicit two-level 32-word

~~~text
02020210212020120102120120201021
~~~

with label 0 the identity, 1 the bridges, and 2 the affine matching. It has net signed affine exponent zero and zero endpoint lamp even before evaluating the formal indeterminates. With adjacent lamp difference \(D\), its equal-exponent collision expressions, up to shifts by powers of \(T\) and signs, are exactly
\[
D,\qquad D-T^2D,\qquad D+T^2D.
\]
There are 60, 32 and 8 raw unequal-exponent prefix pairs of differences 1, 2 and 3, but only 16, 8 and 4 distinct normalized equations. The companion checker reconstructs both profiles directly from the word. Consequently, if the three displayed expressions are all nonzero for either adjacent difference, the union bound produces a simple 32-cycle.

Otherwise each adjacent difference is zero or has \(T^2D=\pm D\). Hence \(T^4\) fixes both differences and fixes both relative lamps \(D_1,D_2\), even though it need not fix \(M\). The Lean file checks the implication for either sign.

## Nine-node exact chart for the resonant branch

Treat each relative lamp as having a cyclic exponent index modulo 4. The eight generators \((e,j)\), \(e\in\{1,2\}\), \(j\in\mathbb Z/4\), evaluate to \(T^jD_e\). At each node the certificate supplies a new 16- or 32-word with net signed affine exponent zero. Its endpoint lamp belongs to the node's lattice of relations, hence its evaluation closes for every \(b\).

For every distinct equal-exponent collision relation, the checker verifies strict nonmembership in the current lattice and adds its four \(T\)-shifts in the child. This is a valid condition whenever that collision is realized. One follows a child only if an equal-exponent collision is unavoidable, since it is independent of \(b\). If none occurs, the remaining collision fraction is at most the theorem's bound: the three chart profiles are \((12,6,0)\), \((6,3,1)\) and \((3,2,2)\), all componentwise below \((16,8,4)\). The checker verifies every link, exact repeated node lattices and strict growth. No branch can continue forever. The root has an empty lattice, and all nine nodes are reached by the replay.

## Reproduction and limits

Run **python3 check_rank_strip.py** under Python 3 with SymPy 1.14.0. It reconstructs the two-level word, the three chart profiles, all lamp differences and the full finite graph of exact integer lattice containments. The word evaluator uses signed suffix powers. Run **lean Resonance.lean** under the existing Lean 4.27/Mathlib pin for the elementary fourth-power identity. The chart and union-bound proof are not end-to-end formalized in Lean. This does not handle arbitrary small displacement images or prove the full Erdős–Gyárfás conjecture.
