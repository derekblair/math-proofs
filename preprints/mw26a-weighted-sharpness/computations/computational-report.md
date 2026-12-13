# MW26a computational reproduction (2026-12-02, bakkie)

## Reproduction and coefficient artifacts

`python3 source-attack-js/verify_independent.py > independent-verify-local.log 2>&1`
completed with exit 0; its actual final timing reports **8.47 seconds**. All
Part A checks and all five Part B witnesses passed.

The first three witnesses use both the Python integer PRS Sturm implementation
and the independent canonical `fractions.Fraction` implementation. The last two
use the Python integer PRS only in the shipped verifier. All five use independent
DL and Tk polynomial generators. Historical C++/GMP outputs additionally cover
all five; do not describe the last two as freshly Fraction-Sturm verified.

`python3 extract_witnesses.py` writes `witness-coeffs.txt` and
`witness-coeffs.json`. It checks DL=Tk for each of the ten individual summands,
degrees 18/21/26/30/57, constants 156/371/601/803/925, and values at 1 by an
independent scalar insertion recurrence. It also checks the uniform polynomial
A_{k,i} at each pair against the PIN's constant and factorial sum invariants,
and confirms simple negative real roots there. The PIN's binomial constant and
factorial value belong to the **uniform** polynomial, not to the two-term
weighted combination.

## Recurrence reconciliation

Before step j, the verifier's tracked `cur_len` is
`3*(j-1) - |S intersect {1,...,j-1}|`: every previous deleted barred letter
contributed 2, and every retained barred letter contributed 3. Thus applying
D_cur_len once when j belongs to S, or D_(cur_len+1) after D_cur_len otherwise,
is exactly the catalogue recurrence with L=3*(j-1)-|S intersect [j-1]|.
The order is **D_(L+1)(D_L(p))**, not its reversal. This invariant gives a general
reconciliation; direct DL=Tk equality is separately checked on all witnesses.

## Small exact Laguerre certificates

Every polynomial splitting over the reals satisfies
`P'(x)^2 - P(x)*P''(x) >= 0` for real x. For a factorization
P=c product_j (X-r_j), away from its roots the left side divided by P(x)^2 is
sum_j 1/(x-r_j)^2; the polynomial identity extends to roots. Equivalently this
inequality follows by induction using
L(fg)=g^2 L(f)+f^2 L(g) and L(X-r)=1. The latter proof needs no divisions and
is convenient for Lean.

All five witness polynomials violate this necessary inequality at small exact
points:

| (k,i) | x |
|---|---:|
| (13,7) | -8 |
| (14,6) | -12 |
| (16,5) | -20 |
| (28,25) | -22/3 |
| (31,4) | -23 |

`python3 verify_laguerre.py > laguerre-verify-local.log` verifies every negative
value using only Python integers and Fraction. `laguerre-certificates.json`
contains P, P', P'', their negative expression, and equivalent integer scaled
values for each point. The exploratory `search_laguerre.py` used installed numpy
to locate candidate points, but neither this search nor floating arithmetic is
part of certificate validation. These certificates establish nonsplitting; the
precise real-root counts still come from Sturm.

## Scope and audit of the k <= 12 global-minimum evidence

The supplied exhaustive C++ program actually loops through **21 open (k,i)
pairs** for 7 <= k <= 12 and 4 <= i <= k-3. It visits all binomial(k,i) subsets
for each such pair. All other (k,i) for k <= 12 are covered by the known positive
families, including single-summand endpoint families i=0,k. Thus "all k <= 12"
is a combination of this finite exhaustive calculation and those established
positive results, not a loop over every pair in the program.

For each family, it computes exact Tk polynomials B_{k,S}; the increasing Mobius
change u=t/(1-t) transports their root order on (-1,0) to that of A on (-infinity,0).
The code bisects each root at 28 dyadic bits and checks the strict separation
max_S upper_bound(root_j) < min_S lower_bound(root_(j+1)), certifying a common
interlacer. No floating point is used. The source comment mentioning 24 bits is
stale: `BITS=28` is what executes.

The helper `count_roots_le` uses `degree - variations(x)` for the root count,
therefore assumes V(-infinity)=degree. The individual-summand theorem guarantees
simple negative roots (and the Mobius map puts them in (-1,0)), so this is a valid
mathematical premise, but the shipped C++ program does not independently assert
these preconditions. Nor does it assert expected generated degree or square
freeness in this particular exhaustive check. These should be made explicit in
the paper; the minimality result is computational, not part of the planned Lean
nonsplitting proof.

A fresh C++ replay completed successfully: all 21 families passed in 27.880066 seconds (exit 0). Initial compilation used an inherited
TMPDIR with an exhausted quota; checking state showed no executable had been
created. Retrying with `TMPDIR="$PWD/build-tmp"` compiled successfully using the
installed compiler and GMP. `/usr/bin/time` is absent, so timing was moved to
Python `time.perf_counter` around the same executable. See
`all-k12-ci-local.log` for actual results.

A strengthened copy, `audit_all_k12_ci.cpp`, explicitly verifies generated degree,
constant terminal Sturm remainder (square freeness), Sturm variation counts at
both infinities and at -1 and 0, and nonzero endpoint values for **every** summand.
It then performs the same 28-bit isolation and strict separation, records the
minimum positive dyadic gap in each family, and exits nonzero on any failed check.
The compiled `audit_all_k12_ci` completed with exit 0 in **30.797726 seconds**;
all 21 complete families passed. Full output is `all-k12-ci-audit-local.log`.
This discharges the precondition checks the shipped code left implicit. It is
still a computational certificate, not a Lean theorem of minimality.

Finally, `python3 verify_exhaustive_generators.py` independently cross-checks DL
and Tk for every subset in the same 21 open families, checks the degree for each,
and checks that each enumeration has exactly binomial(k,i) members. Its full
successful output and elapsed time are in `exhaustive-generators-local.log`.
