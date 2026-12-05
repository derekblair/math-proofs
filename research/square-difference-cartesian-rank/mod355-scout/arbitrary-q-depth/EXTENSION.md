# One low 5-digit and arbitrarily many low 71-digits

The depth-one proof in the parent packet certifies that the maximum transitive Paley tournament on F_71 has nine vertices. A first-difference tournament on length-e 71-words is the lexicographic power of this tournament: distinct words have the direction of their first different digit. In a transitive subset of a lexicographic power, the distinct occupied first digits must be a transitive subset of the base tournament (choose representatives). Each first-digit fiber is independently transitive in the power of length e−1. Induction gives at most 9^e vertices; using a nine-point transitive tournament in every digit attains the bound.

In the one-low-5-digit code with e low 71-digits (e≥1), keep the five fibers A_i but now their elements are words. Exactly the same reasoning applies: adjacent fibers are disjoint, every adjacent union is a transitive first-difference tournament, and its total interval width is at most one. Hence the number of points is at most (5/2)9^e and the total width at most 5/2. For f≥.024, concavity gives moment at most (5/2)9^((1−f)e). Dividing by the threshold for F=5·71^e gives
```
ratio ≤ (5/2) · 5^(−t) · (9^(1−.024)/71^t)^e,
where t=2 alpha−1 and alpha=0.7580758318008816.
```
Exact rational logs verify the geometric factor <1 and the entire bound <1 at e=2. Therefore e≥2 always fails the nominal replacement threshold. The parent packet's sharper 21-point obstruction handles e=1. This excludes all unequal depths with **exactly one** low 5-digit, under the same replacement effort and otherwise fixed benchmark. It does not address at least two low 5-digits, because then an adjacent union need not be a tournament. It also does not constrain alternate component groupings, high-digit-dependent interval schedules, or the published construction.
