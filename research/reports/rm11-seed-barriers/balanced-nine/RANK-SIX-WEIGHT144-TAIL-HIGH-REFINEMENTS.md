# Refined high-flip exclusions at deviations twenty-two and twenty-four

These finite exact checks for Lou–Xu–Wang Open Problem 1
are restricted to rank six, residue weight 144. They are
not Lean verification and do not decide the profile.

At deviation 22, every case with five or more flips is excluded.
All affine rank-five cases are excluded as well, including zero
through three flips. The remaining deviation-22 cases have
at most four flips and affine rank six. The new full-rank
six-flip bank contains 768 ordered means at (m,q)=(18,16);
the five-flip bank has 288 at (18,17). Each collapses to one
affine orbit and its exact signed join is empty. The seven-flip
full-rank scalar bank is empty.

At deviation 24, the nine- and ten-flip scalar banks are empty
in every possible affine rank. The earlier two-deletion lower
bound handles eleven flips and the previous all-flip checker
handles twelve. Thus all nine-or-more-flip cases are excluded.

## Faster but equivalent scalar replay

For an unweighted support S, enumerate the sign quotient classes
that pass the ternary support bound first. A mark negates the
coefficient modulo three. For each mark set, look up compatible
quadratic form sign classes by xor with the good quotient classes.
This enumerates exactly the same pairs as querying the ternary
screen on each pair. For example, at full affine rank and n=18,
only 4,119 of the 5,598 × 2^11 sign classes pass the deviation-20
bound q ≤ 28, across 1,322 affine support shapes.

The signed deletion spectra are independent of the form signs
once the marked set is fixed, so generate them only once per
marked set. The necessary local U bound has seven bins
j=0,2,4,6,8,10,12, with j>12 impossible. Both bins above eight
force an active site. The remaining cost bound assigns the
other active sites in ascending order of the local cost difference
between active and singular labels, relaxing only their geometry.
If that lower bound fails, no actual quadratic mask can pass.
For a retained spectrum, apply the true quadratic mask, then
the exact capped-singular-zero U dynamic program and V budget
intersection as before. The test uses the relaxed bound only
to skip work, never to accept a candidate.

Run **python3 rank-six-144-t22-high-refined.py** with C++20
(optional CXXFLAGS=-march=native).
