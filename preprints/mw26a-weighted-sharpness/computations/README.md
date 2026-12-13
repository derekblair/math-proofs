# Exact computations accompanying the Jacobi–Stirling witnesses

Run all commands from this directory. Python computations use only the standard
library; nothing needs to be installed. All coefficient vectors are in ascending
order. The Lean proofs use the explicit same vectors and kernel-checked Laguerre
inequalities; the Python and C++ programs below independently corroborate the
numbers and provide the additional exact Sturm counts and finite minimality
calculation.

```sh
python3 source-attack-js/verify_independent.py
python3 extract_witnesses.py
python3 verify_laguerre.py
python3 verify_exhaustive_generators.py
```

`extract_witnesses.py` recreates `witness-coeffs.txt` and `witness-coeffs.json` by
cross-checking DL and Tk generators, exact Sturm counts, degree and evaluation
invariants, and the five uniform sums. `verify_laguerre.py` recreates
`laguerre-certificates.json` from those vectors. The first three Sturm witnesses
are freshly verified by both Python integer PRS and rational Fraction paths;
the last two use the integer PRS path. All five have historical independent
C++/GMP verification, preserved in `source-attack-js/` with the corresponding
sources. The small rational Laguerre certificates are separately checked for
all five using only exact arithmetic.

The supplied historical source and logs in `source-attack-js/` are preserved
unchanged. The other `*-local.log` files record fresh execution on bakkie on
2026-12-02. Read `computational-report.md` for the scope of each check, the
normalization, the recurrence reconciliation, and the distinction between the
Lean nonsplitting results and the computational minimality result.

## Exhaustive small-k common interlacers

If an existing C++17 compiler and GMP development files are available, the
following rebuilds and reruns the strengthened exhaustive checker. No toolchain
installation is part of these instructions.

```sh
mkdir -p build
TMPDIR="$PWD/build" c++ -O3 -std=c++17 audit_all_k12_ci.cpp -lgmpxx -lgmp -o build/audit_all_k12_ci
./build/audit_all_k12_ci
```

It checks all 6,756 subsets across the 21 open pairs with 7 <= k <= 12,
4 <= i <= k-3. For every generated polynomial it explicitly verifies degree,
square freeness, the expected Sturm variations at infinities and at -1 and 0,
and nonzero endpoints. It then isolates every root by exact dyadic bisection
and certifies strictly separated common-interlacer intervals. All tests passed;
`all-k12-ci-audit-local.log` records the minimum positive gap for every family.
The known positive families cover the remaining pairs for k <= 12. Therefore
the minimality claim combines this exhaustive computation with the positive
theorems; it is not itself a Lean theorem in this contribution.

For comparison the original checker is
`source-attack-js/check_all_k12_ci.cpp`, with fresh output in
`all-k12-ci-local.log`. `verify_exhaustive_generators.py` independently confirms
DL=Tk and the expected degree for every one of the 6,756 summands used by the
common-interlacer computation.
