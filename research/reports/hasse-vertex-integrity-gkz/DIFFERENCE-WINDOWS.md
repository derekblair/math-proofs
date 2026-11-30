# Exact intervals on marked rank differences

**Theorem.** Given an explicit poset and r marked elements,
one can count exactly the linear extensions satisfying any
collection of inclusive integer windows on marked ranks
and on signed differences of two marked ranks, in
deterministic f(vi+r)·poly(input size) bit time. Here vi
is vertex integrity of the undirected Hasse graph. Bounds are
given in binary and may be negative for rank differences.
Intersections of repeated bounds reduce to one interval per
unordered pair, with orientation accounted for. There is no
enumeration of simultaneous rank vectors.

For context, the distribution of a single exact rank gap is
the statistic in the Kahn–Saks inequality; see the discussion
of that statistic in [Chan and Pak's survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf).
The claim here is an algorithm on the stated parameter, not
a log-concavity result or a priority claim.

## From signed rank gaps to sums of consecutive gaps

As in [the rank-window proof](RANK-WINDOWS.md), fix an anchor
order that contains all marks. Write S_i for the prefix
gap mass before anchor i, with S₀=0 and S_d=D at the final
boundary. If two marks are the i-th and j-th anchors, then

```
  rank(j)−rank(i) = (j−i) + (S_j−S_i).
```

Subtract j−i from the given window. If necessary reverse the
interval orientation and both signs to write the remaining
condition with i≤j. Since the gap mass is between 0 and D,
clip the resulting interval. An ordinary rank window is the
same construction with prefix starting at 0.

Use one left measured row for the sum of monomial mass in
the consecutive gaps [i,j), and one right measured row for
its complement. Add signed and complementary slack columns
exactly as in the rank-window proof. The Wilson identity
makes each extra signed slack pair a constant factor −1,
so the extension does not change the relative weights of
valid assignments. It simply removes the invalid ones.

## Normality and an integer feasibility path

At a generic integral cone point, each measured row now
puts integral lower and upper bounds on a difference
S_j−S_i. The original gap capacities likewise give integral
bounds on S_(i+1)−S_i. Component type counts prescribe the
integral total D. If a real decomposition exists, floor all
prefixes at once. For any integers L,U,

```
  L ≤ S_j−S_i ≤ U
    implies
  L ≤ floor(S_j)−floor(S_i) ≤ U.
```

The implication uses monotonicity of floor and its exact
commutation with addition of an integer. Thus the floored
prefixes satisfy all intervals simultaneously and preserve
the endpoints. Fill exact integer gap amounts, component
columns and all slack pairs by the same greedy allocation
as in the preceding report. This proves saturation for
every cone point. Homogeneity and full lattice generation
are unchanged.

For the specific target parameter, find feasible integer
prefixes directly by difference constraints. An inequality
S_j−S_i≤c is a directed edge i→j of length c, and a lower
bound is the reversed edge. Encode the total with the two
edges enforcing S_d−S₀=D, and the nonnegative increments
with edges enforcing monotonicity. Since the per-gap
capacities p−1 are at least D, there is no extra restriction
from those capacities at this target. With a zero-length
super-source to all vertices, Bellman–Ford detects a negative
cycle (impossible) or gives integer shortest-path potentials
satisfying the inequalities. Subtract the first potential
from all others to put S₀=0. Differences and the fixed total
remain unchanged. The explicit column path can then be
built without guessing any ranks.

All configuration sizes depend only on vi+r, since there
are at most two measurements per retained restriction and
O(r²) distinct restrictions. The same normal contiguity,
interpolation and CRT backend yields exact FPT bit time.
For constrained rank, unrank and uniform sampling, after
taking a minimal prefix validate constraints with both marks
already placed, replace constraints with one placed mark by
ordinary windows on the remaining mark, and keep differences
between unplaced marks. Then proceed by exact suffix counts.

## Verification

`verify-difference-windows.sh` checks Lean's exact
floor-difference lemma and the independent literal signed
fibre replay. That replay agrees with enumeration of labelled
linear extensions on 128 cases, including signed, contradictory,
and satisfiable cases: 400 exact prime checks and 442
constructive feasible paths. The graph-to-machine argument
is written, not end-to-end Lean; the replay is not a runtime
benchmark for the enlarged GKZ transport.

The reference frontend is `python3 difference-windows.py input.json`.
The JSON object has `predecessors` (the bitmask list), optional
`windows` (vertex index to inclusive bounds), and optional
`differences` (entries `[a,b,L,U]` restricting rank(b)−rank(a)).
