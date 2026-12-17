# The full two-bridge graph when both row comparisons commute

Use exactly the vertex and edge convention of OrderTwoFullSlits.EdgeFull.
The vertices are L(r,x), R(r,x) for rows r=0,1 on a nonempty set F.
The within-row edge matchings are the identity and the two permutations
A on row 0 and B on row 1. The first cross matching is L(0,x)−R(1,x);
the other is L(1,x)−R(0,Vx), for another permutation V.

**Theorem.** If A and B are fixed-point-free and A commutes both with B
and with C=VBV⁻¹, then the full graph contains a simple C4, C8 or C16.
No linear or affine structure, group order, or transitivity is required.
Both actual bridge matchings matter in the proof. This is a result for
this specific graph class, not general Erdős–Gyárfás.

Assume no C4/C8/C16. Using the already checked
OrderTwoSlit.pointwise_of_no_short_dyadic on the first slit gives
B(x)∈{A(x),A⁻¹(x)}. Apply it also to the second slit, after reversing
shores and conjugating the row-1 chart by V. That slit has marks A⁻¹
and C⁻¹, which are fixed-point-free and commute. The verified second
slit inclusion and unflip_pointwise yield C(x)∈{A(x),A⁻¹(x)}.
These statements use full graph cycle exclusion only to infer the
corresponding exclusion in each of the two actual single-bridge subgraphs.
The graph already has C4 if some A orbit has period 2, by alternating
its within-row marks; period 1 is excluded by fixed-point-freeness.

On each A-orbit the choice of sign for B is constant: if Bx=A^ε x,
then commutation with A and A⁻¹ gives B(A^k x)=A^ε(A^k x) for every
integer k. The same holds for C. Thus every B orbit and every C orbit
is an A orbit. Because V intertwines B and C, it takes O=A^Z x
bijectively to O'=A^Z Vx; between them it sends the unit A step to
the unit A step or its inverse. The two finite or infinite orbit
periods are equal. A period 4 component directly gives C8 by
alternating its two within-row matchings.

Period 3 already gives a C8 in the first slit: one path from
L(0,x) to L(0,B⁻¹x) takes colors 2,1,0,2 (through L(1,B⁻¹x)).
The other takes the longer two-step row-0 rail arc through the
third coordinate, of length four; their interiors are in
different rows. Hence below the orbit has period at least four,
or is infinite.

## If V moves this orbit to a different orbit

Set s_i=B^(−i)x and t_i=V s_i (0≤i≤3).
They are distinct within each of the two lists and disjoint across
the lists. Each consecutive pair within s or t is a unit A-step
with one consistent direction (the choices need not be the same).
Take the row-0 rail arc from L(0,s_0) to L(0,s_2) (length 4);
then
  L(0,s_2)−R(1,s_2)−L(1,s_3)−R(0,t_3)
(length 3). Take the row-0 rail arc from R(0,t_3) to R(0,t_0)
(length 6). Finally go
  R(0,t_0)−L(1,s_0)−R(1,s_0)−L(0,s_0)
(length 3). Thus C16. The two row-0 arcs are in different
coordinate orbits. Row 1 uses exactly L(1,s_0), L(1,s_3),
R(1,s_0), R(1,s_2); these are pairwise distinct. The four
possible orientations of the two arcs are ordinary Lean
theorems bridge_rect_00, _01, _10 and _11 in the separate
geometry module (with explicit chart hypotheses).

## If V preserves this orbit

Write an orbit element as k, with A(k)=k+1. The coordinate
group is the integers or integers modulo the period.
B acts by k↦k+ε, ε=±1. If ε=−1, change the row-1 L
coordinate by k↦k+1, leaving all other coordinates unchanged.
This swaps the row-1 identity and marked matching, so in the
new graph coordinates B is k↦k+1; the first cross matching
remains identity. The second cross map becomes V'(k)=V(k+1).
If ε=1 use V'=V without re-gauging. As V maps unit steps
to unit steps or their inverses, V' is either k↦c−k or k↦c+k.

For a reflection, V'²=I. A lap of colors 2,0,2,0 traverses one
vertex of each shore/row tag from L(0,k) to L(0,V'k). If V'k=k
this is a C4. Otherwise two laps give C8: at every tag the
two coordinates are distinct, since the prefix maps are bijections.

For translation, if c lies outside {-1,0,1,2,3} in the phase group,
use the moving rectangle again, whose tape is
0101 212 010101 202. In row 0 on the left shore its source and
target vertex coordinates are [0,−1,−2] and [c−3,c−2,c−1];
on the right shore they are [0,−1] and [c,c−1,c−2,c−3].
The cross-list equalities within either shore occur precisely
when c is one of those five near values. Each list itself is
injective at period ≥4 or infinity. Row-1 distinctness is as above.
Hence this is a simple C16. The five near values have direct tapes
(start L(0,0), 0=id,1=marked,2=cross):

    c=-1: 01010212  C8
    c= 0: 0202      C4
    c= 1: 0212      C4
    c= 2: 1212      C4
    c= 3: 01012021  C8

All these close over the integers, and the maximum coordinate
difference at the same shore/row tag is at most two. Thus the
same tapes work modulo any period ≥3 that realizes the indicated
near value. The replay checks graph steps and pairwise distinctness
for every listed witness, with exact coefficient-span or
parameterized inequalities providing the unbounded cases.
