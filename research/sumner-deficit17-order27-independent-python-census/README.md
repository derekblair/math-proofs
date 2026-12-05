# Third exact signed census for the order-27 deficit-17 theorem

This independently reproduces the [complete bridge](../sumner-deficit17-complete-from-27/README.md)
count of 29,261,181,789 qualifying classes at n=27, up to
isomorphism and global arc reversal. It also reproduces the
n=28 regression and independently derives the n=27 predecessor
count 5,536,582,331 with separate corrections for cutoffs 14–16.

This is a Python extension of the previously checked order-28 census.
It uses a bivariate multiset product for incoming capacity,
an independent signed rooted canonical grammar at a single eligible
center, and connected edge subsets to generate the two-center
skeletons. Two-center cases are quotiented by exact colored tree
codes before signed degree enumeration. Their final orbit keys
are sets of exact eligible signed rooted words. This is separate
from the two JavaScript Prüfer/canonicalization routes in the main
packet and from the finite embedding proof.

Verify `sha256sum -c SOURCE.sha256`, then
`python3 -B -u signed-orbits.py | diff - CENSUS-PYTHON.log`.
The exact census is not Lean certification.
