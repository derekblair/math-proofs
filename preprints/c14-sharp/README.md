# Strong cliques in graphs without fourteen-cycles

[Paper (4 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/C14Sharp/Main.lean) · [Proof map](../../lean/docs/c14-sharp.md) · [Verification](../../VERIFY-190.md)

For every integer $\Delta\ge26$, the maximum size of a strong clique in a finite simple graph of maximum degree at most $\Delta$ containing no fourteen-cycle is **$13\Delta-78$**. Thus the original range $\Delta\ge34$ follows, with 364 edges at 34. The threshold 26 is sufficient. Its optimality is open in this argument.

A strong clique is a set of edges such that any two disjoint members have an edge of the host joining their endpoints. Cycles with chords are forbidden as well. Attach $\Delta-12$ private leaves to each vertex of a complete graph on thirteen vertices. Every edge has a core endpoint, so all edges form a strong clique. Every cycle stays inside the thirteen-vertex core.

The [original dossier](../../research/dossiers/c14-strong-clique/) used paper and an exact computer search for the upper bound. The proof here instead specializes the [general even-cycle result](../../research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/) at $k=7$. It uses [the corrected matching lemma](../strong-clique-matching/), a Tutte–Berge decomposition, Woodall's cycle theorem and a weighted cycle argument. Lean proves all these ingredients.

## Lean statements

```lean
import MathProofs.C14Sharp

example (Δ : ℕ) (lo : 26 ≤ Δ) :
    IsGreatest (C14Sharp.sizes Δ) (13 * Δ - 78) :=
  C14Sharp.sharp Δ lo

example (Δ : ℕ) (lo : 34 ≤ Δ) :
    IsGreatest (C14Sharp.sizes Δ) (13 * Δ - 78) :=
  C14Sharp.sharp_from_34 Δ lo
```

## Rebuilding the paper

The source is plain TeX for pdfTeX, and the diagram is part of it. Two fresh builds with pdfTeX 1.40.28 from TeX Live 2025, its Latin Modern Type 1 fonts and a fixed timestamp produced identical PDFs. Shell escape was disabled. From this directory, let `S` be a fresh absolute scratch directory on a disk volume. `LOCK` may name the build lock of the local machine.

```bash
set -euo pipefail
src="$PWD"
exec 9< "${LOCK:-/tmp/math-lean-build.lock}"
flock -x 9
export SOURCE_DATE_EPOCH=1797422400 FORCE_SOURCE_DATE=1
for run in one two; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  (cd "$S/$run" && pdftex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex)
  pdfinfo "$S/$run/paper.pdf" > /dev/null
done
cmp "$S/one/paper.pdf" "$S/two/paper.pdf"
cmp "$S/one/paper.pdf" "$src/paper.pdf"
sha256sum "$src/paper.tex" "$src/paper.pdf"
exec 9<&-
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `76a6b390605cada889fdcd26274ea9610ba6f4b66572f912efb90ceba44a6e4d` |
| [paper.pdf](paper.pdf) | `bf12f830ebf677cadad19552cce63bf7e272323d42158fec4d9cf714dd9ae273` |

## Citation

```bibtex
@misc{mathproofs2026c14sharp,
  author = {{Math Proofs project}},
  title = {Strong Cliques in Graphs without Fourteen-Cycles},
  year = {2026},
  note = {Preprint, 16 December 2026, math-proofs PR \#190},
  url = {https://github.com/derekblair/math-proofs/pull/190}
}
```
