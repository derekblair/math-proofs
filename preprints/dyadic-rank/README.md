# Counting parallel paths on dyadic cuts

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/dyadic-rank.md) · [Verification](../../VERIFY-182.md)

**Partial verification.** The thirty-one-page note proves the rational cut-rank bound for weighted path products, the balanced contraction for parallel paths, and a signed recurrence for injective bicliques. It also gives a fourth-trace identity and a reference inversion for simple cycles. Sections 7–9 cover pivot discovery, application of a stored hierarchy, Gram certificates, small primes, signed CRT, bit-column arithmetic and reverse accumulation of role profiles. Section 10 proves cycle normalization, binary Walsh evaluation and the series-parallel kernel width recurrence. Sections 11–13 derive the sparse basis and projection, multiply stored hierarchies, and recover signed parallel-path totals over a common set of primes. Sections 14–15 cover trie construction, modular word operations and the signed integer sieve with exact normalization. Sections 16–17 give an addressable array for the input, a signed field sieve and a mixed-radix reconstruction with explicit arithmetic charges. Sections 18–19 cover deterministic prime generation, screening, cached Gram matrices and reuse of packed integer projections. Section 20 screens all candidates with one product tree and one remainder tree and charges the exclusion product, given an assumed multiplication charge. Sections 21–23 prove the corrected sixth, seventh and eighth traces for six-, seven- and eight-cycles, with ten, twelve and thirty-five quotient shapes and their coefficients. Section 24 lays out the product and remainder trees as preorder arrays and charges their memory traffic, addresses and loop control, and does the same for the exclusion product. Section 25 multiplies integers by a recursive transform modulo Fermat numbers with an explicit count of full-adder cells, and forms the product tree and the exclusion product with it. Section 26 divides by Newton iteration on this multiplication and runs the remainder trees and the tree screen with implemented products and divisions. Section 27 charges the memory traffic, addresses, control steps and frame stack of both recursions and runs the trees and the screen with the framed recursions. Section 28 runs the leaf contraction on values that count their own ring operations, at the traversal price of the schedule and at the column price of the modular arithmetic. Section 29 charges the support probes of each plan as tallies on the integers at the column price of a count, prices the rest of the sparse plan in residue words, the eliminations of every merge and the tile products of the integer projection given the adjugates, charges the plan once per signed run and the path construction of each residue at the column price of a ring operation, and assembles the plan and a residue budget into a word budget. Section 30 implements the determinant over a prime field on residue words by elimination and expansion along the first column, within three cubes of the word rate at the dimension cubed. The proposed bit times in Section 6 remain open in Lean.

The [main research packet](../../research/rational-parallel-path-homs/PROOF.md) concerns fixed patterns on simple graphs presented in a given order. For the three-path case the target is $\widetilde O(mr+nr^w)$, with $r$ bounding the rational sibling ranks and $w$ an available exact square multiplication exponent. The formal development separates the identity from the cost of obtaining and using the factors.

## Reproduction

The two builds used Tectonic 0.17.0 with cached resources. Both outputs matched byte for byte. On nibbles the `qpdf` command is not installed; the two builds and the checked-in PDF passed `qpdf_check_pdf` from the installed libqpdf 11.9.0, the library behind `qpdf --check`, with no warnings, and a truncated copy was reported as damaged. From this directory, use a fresh absolute scratch directory `S` on a volume with at least 100 GiB available and put that Tectonic executable on `PATH`.

```bash
set -euo pipefail
src="$PWD/paper.tex"
exec 9< /tmp/math-lean-build.lock
flock -x 9
export SOURCE_DATE_EPOCH=1797292800
export FONTCONFIG_FILE="$S/fonts.conf"
printf '%s\n' '<fontconfig/>' > "$FONTCONFIG_FILE"
for run in runA runB; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src" "$S/$run/paper.tex"
  (cd "$S/$run" && tectonic --untrusted --only-cached --keep-logs paper.tex)
  qpdf --check "$S/$run/paper.pdf"
done
cmp "$S/runA/paper.pdf" "$S/runB/paper.pdf"
cmp paper.pdf "$S/runA/paper.pdf"
sha256sum paper.tex paper.pdf
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `aca398897b4b2f09e8dc372677a7560ccb1feaec783d1f4e582fa43747ce29ba` |
| [paper.pdf](paper.pdf) | `0f2dc77368623288d675d0c3c5f64e5a0c90fa23d96324d15d4f97d3086c069a` |

## Citation

```bibtex
@misc{mathproofs2026dyadicrank,
  author = {{Math Proofs Project}},
  title = {Counting Parallel Paths on Dyadic Cuts: Rational Rank, Signed Weights and Injective Bicliques},
  year = {2026},
  note = {Verification note 182, partial formalization},
  url = {https://github.com/derekblair/math-proofs/pull/182}
}
```
