# One and three flips are impossible at half-distance 168

With d=168, the rank-eight setup of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
gives z=88 and m+w=28. In both residue types, w=1 and w=3 are
impossible. This does not exclude all d=168 branches or claim
Lean verification.

## From integer half-rows to binary codes

Use [the flat-flip half-row argument](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md),
which applies at any distance when the flip set is in an affine
3-flat. For either w=1 or w=3, the ternary spectrum restricted to
each frequency side has affine rank seven. The integer spectrum
A of its centered inverse obeys
```
2 A - 6 T = sigma b,    b in {12,-4,-20,-36},
```
where T is the transform of a ternary correction with at most w
points. In particular |A|≤18+3w.

An eight-point full-rank side would have an affine basis of peaks
at absolute level 27 in A. For w=1, this violates the bound
|A|≤21. For w=3, at every such peak the only way to meet
|2A−6T| in {4,12,20,36} is |T|=3 with the matching sign.
Three distinct frequency characters align only on a proper
affine flat (their two differences are independent); their
magnitude-three positions cannot contain an affine basis.
A nine-point full-rank side also fails for both w values:
the twelve signed affine-basis normal forms all have integer
peak at least 36, larger than 18+3w.

For w=1, test additionally a ten-point full-rank side.
Normalize its affine basis and its signs, and enumerate the two
extra columns up to permutation of the seven coordinate rows.
There are 300 signed normal forms. Each has some coefficient A(y)
for which none of T(y)=−1,0,1 makes |2A(y)−6T(y)| admissible.
The exact table replays all 300 cases without assuming that
the three T choices are independently attainable.

Hence the affine-evaluation code of the m-point support has
length and minimum distance at least as follows, and contains
the all-ones word:
```
w=1: [27,9,≥11]
w=3: [25,9,≥10]
```

## Two exact fourth-moment contradictions

Here are short code obstructions specific to these distinct
affine-evaluation columns. For n=m let c_j count nonzero linear
functionals giving smaller side j on the support; this is also
the number of affine codewords of weight j, for j<n/2.
The two constant words are not counted. The possible j values
are 11,12,13 for n=27, and 10,11,12 for n=25. Necessarily
```
sum_j c_j = 255,
sum_j c_j (n−2j)^2 = 256 n−n^2.
```
The second equation is Parseval for the indicator of the
distinct support points, excluding its constant transform
entry n. The integer enumeration has five possibilities
for n=27 and thirteen for n=25.

For any binary linear code C the number of weight-four dual
words equals sum_{x in C} K_4(wt(x))/|C|, where
K_4(j)=sum_i (−1)^i binom(j,i) binom(n−j,4−i).
Indeed the average of a character over C is the indicator
that it annihilates C; sum these averages over all four-coordinate
subsets. The numerator from the two equations ranges by
steps of 32 from 11520 through 11648 for n=27, and from
5216 through 5600 for n=25. None is a multiple of 512.
This is impossible in both cases. No external code-table
bound is needed.

Run `python3 rank-eight-d168-one-three-flip-replay.py` for all
normal forms, code moments, and the integer contradictions.
