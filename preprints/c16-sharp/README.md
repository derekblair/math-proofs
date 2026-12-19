# Strong cliques in graphs without sixteen-cycles

[Paper (5 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/C16Sharp.lean) · [Proof map](../../lean/docs/c16-sharp.md) · [Verification](../../VERIFY-193.md)

For every integer $\Delta\ge42$, the maximum size of a strong clique in a finite simple graph of maximum degree at most $\Delta$ containing no cycle of length sixteen is **$15\Delta-105$**. The proof gives the same formula for every $\Delta\ge30$, the general degree threshold $f(8)=4k-2$. The threshold is sufficient; its optimality is open in this argument.

A strong clique is a set of edges such that any two disjoint members have an edge of the host joining their endpoints. Cycles with chords are forbidden as well. Attach $\Delta-14$ private leaves to each vertex of a complete graph on fifteen vertices. Every edge has a core endpoint, so all edges form a strong clique. Every cycle stays inside the fifteen-vertex core.

This is the sixteen-cycle case of Conjecture 7 of Cames van Batenburg, Kang and Pirot. The statement as printed is false at the boundary $\Delta=2k-2$ by the [one-chord counterexample family](../even-cycle-strong-clique/); the closest prior upper bound, $(2k-1)\Delta+(2k-1)^2$ for every $\Delta\ge1$, is due to Cho, Choi, Kim and Park. The [original dossier](../../research/dossiers/c16-strong-clique/) proves the upper bound from cap 42 on paper with an exact computer search and checks the hairy $K_{15}$ in a Lean 4.34.1 witness file. The library proof here instead specializes [the general even-cycle result](../even-cycle-sharp/) at $k=8$, which gives the range from 30.

## Lean statements

```lean
import MathProofs.C16Sharp

example (Δ : ℕ) (lo : 42 ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes 8 Δ) (15 * Δ - 105) :=
  C16Sharp.sharp_from_42 Δ lo

example (Δ : ℕ) (lo : 30 ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes 8 Δ) (15 * Δ - 105) :=
  C16Sharp.sharp Δ lo
```

## Rebuilding the paper

The diagram is part of the TeX source. The paper is LaTeX with Latin Modern
fonts, built here with Tectonic 0.17.0 in untrusted mode from a local copy of
its file bundle. Two fresh builds with a fixed timestamp produced identical
five-page PDFs, also identical to the committed file. From this directory, let `S` be a
fresh absolute scratch directory on the project volume, `T` the Tectonic
executable and `C` a cached bundle directory for `TECTONIC_CACHE_DIR`.

```bash
set -euo pipefail
src="$PWD"
exec 9< "${LOCK:-/tmp/math-lean-build.lock}"
flock -x 9
export SOURCE_DATE_EPOCH=1797552000
mkdir -p "$S/tmp"
for run in one two; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  printf '%s\n' '<fontconfig/>' > "$S/$run/fonts.conf"
  (cd "$S/$run" && TMPDIR="$S/tmp" FONTCONFIG_FILE="$S/$run/fonts.conf" TECTONIC_CACHE_DIR="$C" \
     "$T" --only-cached --untrusted --keep-logs paper.tex)
done
cmp "$S/one/paper.pdf" "$S/two/paper.pdf"
cmp "$S/one/paper.pdf" "$src/paper.pdf"
pdfinfo "$src/paper.pdf"
sha256sum "$src/paper.tex" "$src/paper.pdf"
exec 9<&-
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `045a9b890529c25dd5b7f57e089dffc56a264437434dfaccb1197795177c92cb` |
| [paper.pdf](paper.pdf) | `2967a93de9355c08f6afe033d37ecc8c3585750a295f86a2ac45f9fa92a0b21b` |

## Citation

```bibtex
@misc{mathproofs2026c16sharp,
  author = {{Math Proofs project}},
  title = {Strong Cliques in Graphs without Sixteen-Cycles},
  year = {2026},
  note = {Preprint, 17 December 2026, math-proofs PR \#193},
  url = {https://github.com/derekblair/math-proofs/pull/193}
}
```
