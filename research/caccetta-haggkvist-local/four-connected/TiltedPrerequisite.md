# A saturated, module-prime normal form for directed-triangle CH

Write CH3 for the assertion that every finite oriented graph of minimum
outdegree at least n/3 has a directed triangle. The following reduction
does not prove CH3 and does not improve a numerical threshold.

## 1. Strictly tilted weighted equivalent

For a finite directed-triangle-free orientation D with positive vertex
weights w and total W, call it a *tilted violation* if every v satisfies
`3 w(N⁺(v)) + w(v) > W`.

CH3 fails iff such a violation exists. One direction follows by making all
weights one. Conversely, strictness permits approximating the finitely
many positive real weights by positive rationals, then scaling to positive
integers. Let n=|D| and take positive k=ceil(n/3). Replace v by the forward
circulant of order 3kw(v)+1 and step set [1,kw(v)]; replace each original
arc by all forward cross arcs. The internal digraph has neither digons
nor directed triangles, because the positive steps around such a cycle
would sum to at most 3kw(v), strictly below the group order. A triangle
across two fibers would require opposite cross directions, and a triangle
across three fibers projects to a directed triangle.

The resulting order is N=3kW+n. The outdegree at every vertex above v is
`k(3w(N⁺(v))+w(v))+d⁺(v)`. Therefore
`3d'−N = 3k(3w(N⁺(v))+w(v)−W)+3d⁺(v)−n ≥ 0`.
This is an exact finite blowup, not a limiting graphon assertion.

## 2. Prime, saturated, arc-covered by induced C4

Take a tilted violation of smallest graph order, and among those choose
one with as many arcs as possible. It is arc-maximal: adding an allowable
arc preserves the tilted inequalities. For every nonadjacent pair a,b,
both a→x→b and b→y→a exist; otherwise the opposite missing arc could be
inserted. This standard saturation observation is already explicit in
Razborov's Theorem 3.2.

An oriented graph module U is a nonempty vertex set such that, for every
external z, the ordered adjacency relation between z and each u∈U is
constant. The minimal violation is module-prime. Suppose
2≤|U|<n. Its induced orientation is smaller, so there is a u∈U with
`3 w(N⁺_U(u))+w(u) ≤ w(U)`. Contract U to one vertex of weight w(U),
leaving the uniform external arcs. External expressions stay identical;
the contracted row is at least that chosen original row, and total
weight stays identical. Quotient triangles lift, so contraction creates
none. This contradicts minimality.

Every arc u→v lies in an induced directed C4. If all predecessors of u
also point to v, delete u and move its entire weight to v. Any external
row that loses outgoing mass also gains an equal amount toward v,
and v's row gains self-weight without losing outgoing weight (v cannot
point to u). The total is unchanged, contradicting minimality. Thus
there is z→u with z not pointing to v. The opposite arc v→z would create
a directed triangle. Saturation gives v→x→z. The four vertices are
distinct; a diagonal between u and x would create a directed triangle,
so the C4 is induced. Unlike saturation alone, this restricts arcs as
well as missing pairs.

## 3. Exact matrix characterization of a minimal violation

Let A be the 0–1 adjacency matrix, B=I+3A. Unlike A, B is automatically
invertible over rationals: B≡I (mod 3), so det B≡1 (mod 3). There is
a minimum-order counterexample satisfying all of §2 and
`x=B⁻¹1>0, y=B⁻ᵀ1>0, S=sum(x)=sum(y)<1`.

Proof: solve the finite LP minimizing sum(q) over q≥0, Bq≥1. A tilted
violation, normalized so its smallest row equals one, is feasible with
sum <1. Any feasible q with sum <1 and support smaller than the graph
would yield a tilted violation on the induced support, a contradiction.
A minimum exists by intersecting the closed feasible set with a bounded
objective sublevel; take an optimal vertex (the optimum face is compact).
It has all coordinates positive. At such a vertex at least n independent
active constraints are needed, with only the n row constraints available.
Thus Bx=1 and x=B⁻¹1. If some y_i=1ᵀB⁻¹e_i<0, then the feasible
perturbation x+sB⁻¹e_i for small positive s lowers the objective. If
y_i=0, this direction is nonzero with zero coordinate sum, so increase s
until some coordinate hits zero, yielding a smaller-support violation.
Thus y>0. Equality of the sums follows by transposition.
Conversely any triangle-free graph with x>0 and sum(x)<1 is already a
tilted violation; the extra conditions constrain the minimum case.

Writing ε=1−S, each x_i is at least ε/2: delete i without a transfer.
At a predecessor of i, the normalized strict row margin decreases by
2x_i; all other rows retain or improve their margin. Thus x_i<ε/2 would
contradict minimality. The reverse orientation with weights y is likewise
a smallest-order violation, so each y_i≥ε/2. In particular S≥n/(n+2).
No turn claims x=y or replaces the finite LP with a spectral radius test.

## An exact obstruction to a symmetry shortcut

The six-vertex orientation with arcs
`04,10,12,25,31,42,43,50,53` is saturated and module-prime, has
no directed triangle, and covers every arc by an induced C4. It has
both inverse vectors positive but unequal:
`x=(2,5,2,2,5,5)/17` and `y=(5,2,5,5,2,2)/17`.
Both sums are 21/17, so it is not a CH counterexample. The independent
eight-vertex control similarly gives unequal positive vectors with
S=11503/10934. These are counterexamples to deducing x=y from the
structural conditions and positivity alone, not to any statement that
also assumes S<1.

## Sources and scope

- [Razborov, *On the Caccetta–Häggkvist Conjecture with Forbidden Subgraphs*](https://arxiv.org/abs/1107.2247),
  §2 lexicographic extremal constructions and Thm. 3.2 saturation/diagonals.
- [*Total Domination and the Caccetta–Häggkvist Conjecture*](https://www.gerad.ca/~alainh/Caccetta.pdf),
  exact prior unshifted weighted LP Aω≥1, basic support argument, and
  blowup from its rational optimum (Thms. 5–6). The shifted formulation
  above is different: its positive diagonal permits module contraction
  and exact mod-3 invertibility. Historical priority of the joint
  normal form has not been established by this preliminary source check.
- [Hladký–Králʼ–Norine](https://arxiv.org/abs/0908.2791), published numerical bound 0.3465.
  The [public de Joannis de Verclos thesis](https://remi-de-verclos.github.io/manuscript.pdf)
  §§3.4.4–3.5 independently documents ≤0.339 and separately reports 0.3388.

Replay: `lean Prime.lean` checks local arithmetic and the abstract saturated
C4 implication. `python examples.py` verifies four exact tilted equality
controls with rational linear algebra and tests a stronger canonical-weight
hypothesis on small module-prime saturated orientations. Neither replay
formalizes the graph blowup or finite LP theorem.
