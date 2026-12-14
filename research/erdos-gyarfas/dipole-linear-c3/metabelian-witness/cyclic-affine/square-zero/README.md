# Three-level affine strips with a square-zero power

**Theorem.** Let \(M\) be any abelian group and \(T\) an automorphism. Take three consecutive levels of the slope-zero strip with an identity matching, bridges from left level \(e\) to right level \(e+1\), and local affine matching \(P_e(b)=Tb+v_e\). Assume distinct endpoints of the matchings. If
\[
(T^r-I)^2=0\quad\text{for some }r\in\{1,2,3,4,5\},
\]
there is a simple cycle of length 4, 8, 16, or 32 within these levels. Only three distinct consecutive lifted levels are required in a wrapped strip. The result does not require \(M\) to be finite, and it is not an order-\(r\) assumption on \(T\).

## The formal lattice coordinates

Write \(N=T^r-I\), so \(N^2=0\) and \(T,N\) commute. At each level \(e\) the formal module has \(2r\) slots, representing \(T^j v_e\) and \(NT^j v_e\) for \(0\le j<r\). For every integer \(q\), \((I+N)^q=I+qN\), including negative \(q\) since \(I-N\) is the inverse. This gives an exact action of every integer power of \(T\) on the formal slots. The independent verifier instead builds the integral matrix of \(T\) on the slots and checks its determinant is a unit and its \(r\)th power minus identity squares to zero.

As in the other [three-level charts](../finite-periods/README.md), start a candidate at fiber point zero. At a node the endpoint difference belongs to a lattice \(L\) of formal relations known to evaluate to zero. If the candidate is not simple, one of its same-shore, same-level prefix differences also vanishes, and the corresponding child adds its first \(2r\) translates by powers of \(T\). These shifts are valid, and the lattice grows strictly. The checker independently calculates every prefix by signed suffix powers. A separate leaf tests \((T-I)(v_{e+1}-v_e)=0\) for both adjacent pairs; then the [commuting-triple theorem](../commuting-triple/README.md) applies.

An orbit leaf with dyadic \(m\le16\) verifies that \(S_m(T)v_e\) is in the lattice after adjoining all columns of \(T^m-I\) on the formal slots. If the leaf is reached, the lattice evaluates to zero and the extra columns evaluate into the image of \(T^m-I\) on \(M\). The condition implies that the affine map has a point with period dividing \(m\). For \(m=1\) that contradicts distinctness; otherwise its exact period is a power of two between 2 and \(m\), giving a simple alternating two-color cycle of twice that period. This is only a sufficient certificate test for existence of such a point, and does not impose it on the zero fiber point.

## Replay and limits

Run **bash replay.sh** with Python 3 and SymPy 1.14.0. The source rebuilds the five charts (852, 1,644, 2,317, 2,464 and 1,475 nodes), replays every lattice and verifies the frozen output digests. The separate Lean [square-zero iterate proof](../order-reduction/UnipotentOrder.lean) concerns the algebraic identity only. The entire chart argument is not formalized in Lean. This does not settle the arbitrary-\(T\) case or the full Erdős–Gyárfás conjecture.
