# A one-step triangle-free capacity inequality

Consider any finite loopless simple directed-triangle-free orientation P with
strictly positive vertex weights, split into two nonempty strata T,U. Write
p1,p2 for their weight sums and P for their total. The weighted internal
tilted scores x_v+3x(N⁺(v)) take the constant values α on T and β on U.
Let Eij be the ordered inter-stratum arc masses Σ x_u x_v over arcs from i
to j (E22 is defined similarly for arcs inside U).

Take v∈U of weight e, and write a for its outneighbor weight, b for
its inneighbor weight, h for the weight of its outneighbors in T and Q
for the sum of squares of its outneighbor weights. Then 3a=β−e.
Triangle-freeness forbids any arc from its outneighbors to its inneighbors.
Multiplying each outneighbor's row by that vertex's weight and summing,
internal arcs contribute at most 3(a²−Q)/2 by orientation of unordered
pairs, and the diagonal contributes Q. The only remaining destinations
are nonneighbors of v with weight P−e−a−b. Hence
`βa+(α−β)h ≤ 3a(P−e−b)−(3/2)a²−Q/2`.

Multiply by 6 and substitute 3a=β−e. Multiply the resulting inequality
by e and sum over U. Since `3(E21+E22)=βp2−Σ_U e²`, elimination gives

```
5β²p2 + 6β E12 + 6(α−2β)E21 − 6Pβp2 + R ≤ 0,
R = Σ_{v∈U} [ e²(6(P−b)−5e) + 3e Q ].
```

The absence of loops gives P−b≥e, so R≥Σ_U e³>0. For a uniform
lower bound δ on each vertex weight, a sharper inequality is
`R ≥ (β−δ)Σ_U e² + δβp2 ≥ (2βδ−δ²)p2`.
Indeed no digon gives P−b≥e+a, so 6(P−b)−5e≥2β−e≥β;
also Q≥δa. Multiply these bounds in the displayed R formula.
The label-swapped inequality also holds.

For the P4 prototype canonical equations give α=81p2−11 and β=4−27p1.
The exact tests derive, rather than assume, the model's excluded
point (97,99)/700 and show (197,199)/1400 still passes both one-step
inequalities, the sharp uniform-slack versions, elementary directed
density and simultaneous arc masses (3/200,1/10000). This surviving
aggregate profile has α+β>p1+4p2. It does not refute that proposed
conditional **graph** inequality; it rules out its derivation from these
relaxations alone. The formula proposed by the external hostile analysis was independently
reconstructed and then proved here.

## Both actual strata must be nonsingletons on this trial support

On the established trial support (two types in P, one singleton module
opposite), the exact separator and singleton equations express all
forward weights in terms of (p2,q). Reading every proper union witness
as a disjunction and clipping the unit square by the rational halfplanes
leaves exactly the triangle with vertices (1/7,1/7), (312/2185,83/437),
(11/78,23/104). It is safe to include W=1 and zero weights as a relaxation.
Across this triangle, the linear quantity α−3p1 is at least 1/104.
If U were a singleton, every T vertex would have to send to that
singleton: otherwise its entire internal tilted score is at most
3p1−2x_v<α. But an all-forward interface is impossible by the
independent signed one-way certificates. In the reverse orientation
reflection of K exchanges the two strata, so T cannot be a singleton
either. This is conditional on this support, not a classification
of all realizable supports.

## Replay

`sha256sum -c SHA256SUMS && python replay.py && python quad_region.py && python path_boundary.py`.
replay.py independently checks the one-step derivation and uniform
atomic correction on 3,310 exact two-score controls. quad_region.py
is an exact Fraction polygon calculation, not floating point.
Lean `OneStep.lean` (with mathlib) kernel-checks the scalar expansion,
elimination, positivity, and strengthened slack arithmetic; it does
not formalize the directed-graph capacity argument or the CH conjecture.
