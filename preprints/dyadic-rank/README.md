# Counting parallel paths on dyadic cuts

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/dyadic-rank.md) · [Verification](../../VERIFY-182.md)

**Partial verification.** The thirteen-page note proves the rational cut-rank bound for weighted path products, the balanced contraction for parallel paths, and a signed recurrence for injective bicliques. It also gives a fourth-trace identity and a reference inversion for simple cycles. Sections 7–9 cover pivot discovery, application of a stored hierarchy, Gram certificates, small primes, signed CRT, bit-column arithmetic and reverse accumulation of role profiles. Section 10 proves cycle normalization, binary Walsh evaluation and the series-parallel kernel width recurrence. Sections 11–13 derive the sparse basis and projection, multiply stored hierarchies, and recover signed parallel-path totals over a common set of primes. The proposed bit times in Section 6 remain open in Lean.

The [main research packet](../../research/rational-parallel-path-homs/PROOF.md) concerns fixed patterns on simple graphs presented in a given order. For the three-path case the target is $\widetilde O(mr+nr^w)$, with $r$ bounding the rational sibling ranks and $w$ an available exact square multiplication exponent. The formal development separates the identity from the cost of obtaining and using the factors.

## Reproduction

The two builds used Tectonic 0.17.0 with cached resources. Both outputs matched byte for byte. From this directory, use a fresh absolute scratch directory `S` on a volume with at least 100 GiB available and put that Tectonic executable on `PATH`.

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
| [paper.tex](paper.tex) | `73aa75b24691d6678dd50e1994862f4d31ef9e1fb521de344802900c45ad7aba` |
| [paper.pdf](paper.pdf) | `91ea1bf9dea6c88b7abfdbd6cd24788923b8699a2e3d531207195434c4706c7e` |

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
