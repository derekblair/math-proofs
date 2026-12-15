# Sharp strong cliques in C₆-free graphs

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/c6-sharp.md) · [Verification](../../VERIFY-177.md)

For every integer $\Delta\ge 5$, the largest strong clique in a finite simple graph of maximum degree at most $\Delta$ with no six-cycle has **$5\Delta-10$ edges**. A strong clique is a set of edges. Any two disjoint edges in the set must have an edge of the host graph joining their endpoints. The joining edge can lie outside the set. The cycle exclusion includes cycles with chords.

The maximum is attained by giving every vertex of a complete graph on five vertices $\Delta-4$ private leaves. All ten core edges and all $5(\Delta-4)$ leaf edges form a strong clique. Every cycle stays in the five-vertex core.

The lower endpoint matters. At cap four the [one-chord construction](../even-cycle-strong-clique/) gives eleven edges, exceeding the formula by one.

## Lean statement

```lean
import MathProofs.C6Sharp

example (Δ : ℕ) (lo : 5 ≤ Δ) :
    IsGreatest (C6Sharp.sizes Δ) (5 * Δ - 10) :=
  C6Sharp.sharp Δ lo
```

[The definition of `sizes`](../../lean/MathProofs/C6Sharp/Main.lean) ranges over all finite host orders. The [upper bound](../../lean/MathProofs/C6Sharp/Upper.lean) uses a maximum matching among the selected edges. For matching sizes three and four, Lean checks a finite list of possible graphs on the matched endpoints, then bounds the contribution of all exterior vertices. The [attaining graph](../../lean/MathProofs/C6Sharp/Witness.lean) supplies the other half of `IsGreatest`.

## Reproduction

The [verification record](../../VERIFY-177.md) covers the Lean build, [axiom audit](../../lean/C6SharpAudit.lean), kernel replay and the two independent PDF builds. Both copies of the six-page paper were byte-identical.

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `27bebb7ff13bd75931c393fc9ed04d36715e3ff6dfa8dee5d41a6551a4e3fa99` |
| [paper.pdf](paper.pdf) | `a162e9a4dd9e626bd633e087e2669d51b336c27beb52b590c2e2484cf0abd230` |

From this directory, use Tectonic 0.17.0 with the cached v33 bundle. Set `S` to a fresh absolute scratch directory on a volume with at least 100 GiB free. The short driver passes the original vector drawing to xdvipdfmx and uses upright text in the running heads. The mathematical source stays unchanged.

```bash
set -euo pipefail
src="$PWD"
exec 8< "$(git -c core.hooksPath=/dev/null rev-parse --path-format=absolute --git-common-dir)/lean-build.lock"
exec 9< /tmp/math-lean-build.lock
flock -x 8
flock -x 9
export SOURCE_DATE_EPOCH=1797292800
export FONTCONFIG_FILE="$S/fonts.conf"
printf '%s\n' '<fontconfig/>' > "$FONTCONFIG_FILE"
for run in runA runB; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  cd "$S/$run"
  cat > driver.tex <<'TEX'
% Tectonic / XeTeX adapter for the pdfTeX figure and running head.
\def\pdfliteral#1{\special{pdf:content #1}}
\AtBeginDocument{\let\slshape\upshape\let\scshape\upshape}
\input{paper.tex}
TEX
  tectonic --untrusted --only-cached --keep-logs driver.tex
  qpdf --check driver.pdf
done
cmp "$S/runA/driver.pdf" "$S/runB/driver.pdf"
cmp "$S/runA/driver.pdf" "$src/paper.pdf"
sha256sum "$src/paper.tex" "$src/paper.pdf"
exec 9<&- 8<&-
```

## Citation

```bibtex
@misc{mathproofs2026c6sharp,
  author = {{Math Proofs project}},
  title = {Sharp Strong Cliques in {$C_6$}-Free Graphs},
  year = {2026},
  note = {Preprint, 15 December 2026, math-proofs PR \#177},
  url = {https://github.com/derekblair/math-proofs/pull/177}
}
```
