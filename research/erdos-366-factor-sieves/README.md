# Erdős #366: exact finite replays and factor-first algorithms

This dossier contains two independent research scopes. The unrestricted existence question remains open.

- [All cube-full successors](whole-band-1e27/README.md): exact search of the new band (10^26,10^27] with 2,482,329,060 successors, independent prime-power census, zero forward pairs.
- [Next whole band](whole-band-1e28/README.md): exact search of the entire band (10^27,10^28] with 5,353,363,721 successors, independent prime-power census, zero forward pairs, fresh full replay.
- [Perfect-power successors](perfect-power-branches/README.md): seven separately stated restricted searches. The elementary factor split gives a bit-complexity advantage over an exact scan of each base when the Euler totient of the exponent is at most four. Results beyond 10^28 here cover only the given perfect-power families.

Source, scripts, finite-check receipts, and pinning instructions are included. Each directory is a standalone replay and does not change the repository's main Lean build or its toolchain. Lean checks the arithmetic, not the end-to-end C++ sweeps. See the linked READMEs for requirements and the optional full replays.

## Forward-fix verification

The pure-cube wheel uses the exact modulus 27059103482512229401 in unsigned 128-bit arithmetic, including the reduced residue. The former uint64 product wrapped to 8612359408802677785 and could reject valid first-factor candidates in the larger restricted searches. The corrected wheel agrees with direct prime-square residues throughout the pure39, reverse 10^12 and pure48 generated domains. The included [wheel audit](perfect-power-branches/cubic-quartic/wheel_audit.py) reproduces the old/fixed comparison and runs during the cubic replay.

This overflow did not change the cube cases needed for the two whole-band results. For n≤10^28, a³=n+1 gives a≤2154434690 because 2154434690³≤10^28+1<2154434691³. Hence the tested quadratic is at most a²+a+1=4641588835629830791, below the wrapped modulus; dividing by 3 only reduces it. Both old and fixed reductions leave these inputs unchanged. For 10^27 the corresponding bounds are a≤1000000000 and a²+a+1≤1000000001000000001. The separate noncube wheel modulus, 49770428644836900, also fits uint64.

All 19 standalone Lean files are verified with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, with all nine package revisions matching `lean/lake-manifest.json` on this branch. The three `Rough.lean` copies have proof-only repairs; all 137 named theorem signatures are unchanged. Set `LEAN_BIN` to the matching direct Lean executable and `MATHLIB_ROOT` to its built Mathlib checkout. The earlier 4.27 / `MATHLIB-REVISION.txt` pair remains unverified because its Mathlib cache was unavailable; no cache was fetched. The master 4.35.0 port, including `NormalForm.lean`, remains separate work. These limits apply also to the original toolchain instructions in the whole-band READMEs.
