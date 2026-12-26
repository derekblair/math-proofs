# Upper-flip branches of the rank-six weight-144 tail

This is an exact computational exclusion, not a Lean certificate.
The target is [Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897);
the entire weight-144 residue case is not decided here.

With the earlier results, the surviving ranges of flip counts
are bounded as follows. A listed range is not a claim that any
candidate exists.

| Deviation | Only remaining flip counts |
|---:|---|
| 22 | None |
| 24 | 0–5 |
| 26 | 0–6 |
| 28 | 0–7 |
| 30 | 0–8 |
| 32 | 0–9 |

At deviation 22 and affine rank six, the zero-, one- and two-flip
scalar banks are empty. The three-flip bank has two affine
mean orbits, both rejected by the signed join. At four flips,
the (18,15) and (18,18) banks give three and fourteen affine
orbits, with empty signed joins. The last bank (22,15) gives
three mixed histogram classes and zero compatible triples.
All affine rank-five cases had already been excluded.
The entire deviation-22 branch is therefore excluded.

The later rows combine the previous whole-flip and small-deletion
bounds with new scalar and signed checks. If a row is not
eliminated by the exact scalar condition, the executable checks
either an exact signed join or a necessary marked-row condition
on the exterior hyperplanes. At deviation 24 with six flips,
the largest marked cases have eight and four affine tag orbits
and no signed row. At deviation 28 with eight flips and eight
compulsory directions, no set of at most two exterior tags can
meet all required pure halfspaces twice.

For the executable, run **python3 rank-six-144-tail-upper-branches.py**
with a C++20 compiler. For CPUs with AVX-512BW, the optional
CXXFLAGS=-march=native runs a byte-lane Walsh transform on all
64 directions at once. Gray-code iteration updates each transform
by twice a single Walsh character as one sign flips. The values
remain in [-32,32], so signed-byte arithmetic is exact. The
fallback is the scalar algorithm, and seven control banks gave
byte-identical ordered results. This optimization is for the
replay, not an asymptotic improvement claim about the original
Boolean-function problem.
