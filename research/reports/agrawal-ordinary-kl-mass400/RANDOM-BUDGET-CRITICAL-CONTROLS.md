# Critical tilt: small-horizon exact witnesses

This is a diagnostic for the open critical-order question in [RANDOM-BUDGET-SHARP-ORDER.md](RANDOM-BUDGET-SHARP-ORDER.md), not a claim of a new asymptotic rate. No Lean run.

## Two trials, rational limiting lower bound

Take first-step success probability p, then success probability 2/5 after failure and 7p/9 after success. On each path substitute the realized probability average into the KL statistic and take p↓0. On the failure branch the two contributions have sum tending to 5/x−4/x² for x=2−2/5=8/5, giving 25/16. On the success branch their sum tends to 1/(2(1+c))+4c/(1+c)² for c=7/9, giving 81/64. Thus G_2(1)≥181/64=2.828125, not necessarily equality. Both constants follow by cancelling a single factor of p in the paths on which the realized budget vanishes.

## Four trials, a fully rational witness

The table gives the success ticks j of the next trial (probability j/128) as a function of past outcome bits:
```
prefix      j
empty       1
0           7
1           1
00          39
01          4
10          1
11          1
000         62
001         21
010         5
011         4
100         1
101         1
110         1
111         1
```
For a leaf with count k and accumulated ticks a, multiply its exact probability by (128k/a)^k (128(4−k)/(512−a))^(4−k), with zero exponent interpreted as 1. Summing the sixteen fractions gives exactly
```
9109942617375670543480677896531 / 2323179318223316491380389376000 > 3.92.
```
This independently checks the selected policy, regardless of whether the grid optimization that suggested it was accurate.

Floating Bellman exploration over n≤12 and probability grids 1/16, 1/64, 1/128, 1/512 finds no clear evidence of superlinear growth. At n=12 the finest grid gives about 6.99, against the rigorous simple asymptotic-family lower bound about 5.61. A finite probability grid cannot upper-bound the full problem, and the n=2 example shows that its optimum can sit in a boundary layer whose scales lie off the grid. No claim of optimality.
