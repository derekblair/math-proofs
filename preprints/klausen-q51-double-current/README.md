# Counterexamples to positive association and monotonicity of the double random current

Public research review draft, 26 December 2026.

- [Paper (PDF)](paper.pdf) · [LaTeX source](build/main.tex)
- [Evidence and disclosure](EVIDENCE.md)
- [Seven unchanged independently replayed Lean certificates](certificates/)
- [SHA-256 manifest](SHA256SUMS)

This addresses both parts of Frederik Ravn Klausen's Question 5.1 in *On monotonicity and couplings of random currents and the loop-O(1)-model*, ALEA 19 (2022), 151–161, p. 157, DOI [10.30757/ALEA.v19-07](https://doi.org/10.30757/ALEA.v19-07). It gives an explicit seven-vertex simple planar counterexample to positive association at all uniform couplings 0 < x < 1, a finite induced square-lattice counterexample at all such couplings, and a uniform-coupling stochastic-monotonicity counterexample.

The mathematical model bridge and full manuscript are written proofs independently checked by AI reviewers, not an end-to-end Lean theorem of random currents. The seven Lean certificates independently passed 95 axiom audits, and verify the named algebraic, geometric and finite probability components. No priority or human peer-review claim is made. Prior statements of non-FKG are acknowledged in the paper. The separate set-to-set connectivity Q1.1, infinite-volume questions, full rectangular grid domains, and minimality are not addressed.

## Reproduction

The seven files are self-contained imports of Mathlib. Their exact review toolchain is Lean 4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52) and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, not the current root project's newer toolchain. This intentionally keeps the verified sources unchanged and does not modify the repository's existing Lean build.

From this directory, with the pinned Mathlib dependency checkout/cache already present:

```bash
sha256sum -c SHA256SUMS
LEAN=/absolute/path/to/lean-4.34.1/bin/lean \
MATHLIB_PACKAGES=/absolute/path/to/pinned/.lake/packages \
bash certificates/verify.sh
```

The script checks the Mathlib revision and Lean version, replays all files individually with trust level 0 and warning-as-error, and checks the actual axiom audit output. It does not install dependencies or fetch caches. The memory ceiling can be set with LEAN_MEMORY_MIB (default 32768). The paper builds using two pdfLaTeX passes in build/.

## Attribution and license

Technical contributions are attributed to AI agents Brian, Euler and Peter; fleet coordination to Bossman. Derek Blair directed the programme and authorized the repository draft. These are not human authorship or human peer-review claims. The original contribution is distributed under the repository's [Apache License 2.0](../../LICENSE). No third-party paper or recording is redistributed. Exact model identifiers not established by the evidence are not invented.
