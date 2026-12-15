# Dense disjoint rails: a factorial cut-off

This strengthens the [finite fixed-surplus bound](EXPLICIT-STRIP-BOUND.md)
without changing its structural hypotheses, and therefore applies to
any minimum-order, minimum-size Erdős–Gyárfás counterexample. It is
an analytic proof with finite reproducible controls, not Lean-checked
or a resolution of the unrestricted conjecture.

**Proposition.** Take $F(2)=2$, $F(3)=8$, and
$F(w)=256wF(w-1)$ for $w\ge4$.
Any conforming word on at most $w$ wires of length at least
$F(w)$ contains a simple lifted dyadic cycle of length at most
$F(w)$. Thus one can replace the previous $F(10d)$ by
$8\cdot256^{10d-3}(10d)!/6$ in the fixed-surplus bound.
In particular, with natural logarithms, a hypothetical globally
minimum counterexample on $n$ vertices must have
$$
  \ell \ge \frac{2n}{3}
    +\left(\frac{1}{30}-o(1)\right)
      \frac{\log n}{\log\log n}
$$
vertices of degree three. This improves the earlier double-logarithmic
surplus, not the leading $2/3$ coefficient in the
[Ducoffe–Dumitru structural bound](https://arxiv.org/html/2609.28594v1).

## Proof

Use the definitions of wires, conforming word, internal edges, and
triangle expansion from the preceding note. Every internal edge
meets a slot at exactly one end. For a simple cycle of length $k$
with $q$ active tiles, we have $k/2\le q\le k$ and the lengths
of its simple lifts cover every integer in $[k+q,k+2q]$.
In particular, a quotient 4-cycle always has an 8-cycle lift.

For $w=2$, two events would produce parallel edges. For $w=3$,
take the first four positions. If they use at most two labels they
cannot form a conforming word. Otherwise their eight incidences
on exactly three labels give five internal edges: a label with $a$
occurrences contributes $a-1$ edges. Simplicity makes the graph
$K_4$ minus an edge, which has a 4-cycle. This gives the base cases.

For $w\ge4$ take a prefix of $N=128wL=F(w)$ positions, where
$L=2F(w-1)\ge16$. As in the earlier proof, a disconnected wire
interaction in any $L$-window yields an inherited conforming
subword of at least $L/2$ positions on at most $w-1$ labels:
retain the heavier union of interaction components, counting unused
labels as isolated vertices. Induction gives the desired lift in
that subword. Hence assume every such window has connected wire
interaction, and in particular every wire occurs in every window,
so each chronological wire edge spans at most $L$ positions.

### Replacing sparse Menger rails with dense integral flow

Split every event into an input and output connected by a capacity-one
arc of weight one. Direct each wire edge chronologically between the
corresponding output and input. A source can enter any wire at its
first occurrence, and a sink can be reached from any wire's last
occurrence. All other arcs have capacity two and weight zero.
Send $2/w$ units along each nominal wire. This is feasible: every
event is on exactly two wires and therefore carries load $4/w\le1$.
The fractional flow has total value two and weight exactly $4N/w$.
Integrality of a fixed-value capacitated flow polytope with integer
balances and capacities gives an integral flow of weight at least
that of this feasible flow. The chronological network is acyclic,
so it decomposes into two vertex-disjoint rails visiting at least
$4N/w=512L$ events in total. This density estimate is the only
change needed to avoid a quadratic recurrence.

### Overlapping lift intervals

The first and last rail vertices lie in the first and last
$L$-windows. Each intervening $L$-window contains part of each
rail, since rail edges span at most $L$. For $j=0,1,\ldots,64w-2$
take the $L$-window starting at position $L+2Lj$, indexing from
zero. Its interaction graph is connected. Hence the two rails have
a connecting path within that window (follow the participating wires);
trim the path until it has no rail vertex in its interior. Fix
connector zero. Connector $j\ge1$ and the two intervening rail
segments form a simple cycle of length $k_j$; let $s_j$ be the
sum of the lengths of those two segments, and $q_j$ the active
count of the cycle.

The two rail segments extend monotonically, and each step
adds fewer than $6L$ rail edges, since each segment's moving endpoint
travels fewer than $3L$ positions. Also $s_1<6L$.
The last window starts at $N-3L$ and the first ends at $2L-1$.
At most $10L$ visited events in total are lost before the first
and after the last pair of connector endpoints. Consequently
$s_{64w-2}\ge512L-10L-2>240L$, accounting for one
vertex-to-edge conversion per segment.

Take the first $j$ with $s_j\ge48L$. Then $s_j<54L$ and
$k_j<56L$. From there onward $q_j\ge24L$. The cycles of
successive $j$'s differ in fewer than $8L$ edges (two rail
extensions and the two moving connectors), so at most $16L$
active statuses change and the starting lengths $k_j+q_j$
differ by less than $24L$. Their lift intervals overlap because
each has width $q_j\ge24L$. The first start is below $112L$,
so the next power of two is below $224L$. The final upper
endpoint exceeds $240L$; the connected union contains that
power of two. It is less than (N). This completes induction.

### Surplus consequence

For $d=\ell-2h\ge1$, the previous note gives good cut width
at most $10d$ and at most $H_0=\lfloor 35d/2\rfloor$
exceptional high labels. If there is no dyadic cycle, every
regular run has fewer than $F(10d)$ events, and
$$
 n=d+3h \le d+3[H_0+(H_0+1)(F(10d)-1)] .
$$
Taking logarithms gives $\log n\le 10d\log d+O(d)$.
If $d>\log n$ the claimed asymptotic estimate already holds;
otherwise substitute $\log d\le\log\log n$ and use
$\ell=(2n+d)/3$. The prior treatment of $d=0$ is unchanged.

The argument leaves open counterexamples whose surplus is above
this lower bound. It makes no claim of a positive density gap.

## Replay

Run `python dense_rails_replay.py` (standard library only). Controls are
24 labelled three-wire words, 30 shorter flow/connector fixtures
(widths 4, 5, 6, 8, and 10), and one 8,192-event full-constant fixture
with a literal 2,048-cycle lift. The controls do not substitute for
the integral-flow and lift-interval proofs above.
