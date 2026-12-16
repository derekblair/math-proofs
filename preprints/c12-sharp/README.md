# Strong cliques in graphs without twelve-cycles

[Paper (4 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/C12Sharp/Main.lean) · [Proof map](../../lean/docs/c12-sharp.md) · [Verification](../../VERIFY-189.md)

For every integer $\Delta\ge22$, the maximum size of a strong clique in a finite simple graph of maximum degree at most $\Delta$ containing no twelve-cycle is **$11\Delta-55$**. Thus the original range $\Delta\ge27$ follows, with 242 edges at 27. The threshold 22 is sufficient. Its optimality is open in this argument.

A strong clique is a set of edges such that any two disjoint members have an edge of the host joining their endpoints. Cycles with chords are forbidden as well. Attach $\Delta-10$ private leaves to each vertex of a complete graph on eleven vertices. Every edge has a core endpoint, so all edges form a strong clique. Every cycle stays inside the eleven-vertex core.

The [original dossier](../../research/dossiers/c12-strong-clique/) used a finite search for the large-degree upper bound. The proof here instead specializes the [general even-cycle result](../../research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/) at $k=6$. It uses [the corrected matching lemma](../strong-clique-matching/), a Tutte–Berge decomposition, Woodall's cycle theorem and a weighted cycle argument. Lean proves all these ingredients. The small-cap results in the dossier are separate from the paper.

## Lean statements

```lean
import MathProofs.C12Sharp

example (Δ : ℕ) (lo : 22 ≤ Δ) :
    IsGreatest (C12Sharp.sizes Δ) (11 * Δ - 55) :=
  C12Sharp.sharp Δ lo

example (Δ : ℕ) (lo : 27 ≤ Δ) :
    IsGreatest (C12Sharp.sizes Δ) (11 * Δ - 55) :=
  C12Sharp.sharp_from_27 Δ lo
```

## Rebuilding the paper

The diagram is part of the TeX source. Two fresh builds with Tectonic 0.17.0, the local cached bundle and a fixed timestamp produced identical PDFs. From this directory, let `S` be a fresh absolute scratch directory on the project volume.

```bash
set -euo pipefail
src="$PWD"
exec 9< /tmp/math-lean-build.lock
flock -x 9
export SOURCE_DATE_EPOCH=1797336000
export FONTCONFIG_FILE="$S/fonts.conf"
printf '%s\n' '<fontconfig/>' > "$FONTCONFIG_FILE"
for run in one two; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  (cd "$S/$run" && tectonic --only-cached --untrusted --keep-logs paper.tex)
  qpdf --check "$S/$run/paper.pdf"
done
cmp "$S/one/paper.pdf" "$S/two/paper.pdf"
cmp "$S/one/paper.pdf" "$src/paper.pdf"
sha256sum "$src/paper.tex" "$src/paper.pdf"
exec 9<&-
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `b8cfb6cfff33d691d666ebafcddd57fa4217be0b69c6d33ef033d69c495f95d3` |
| [paper.pdf](paper.pdf) | `eec573563794c3fd58fa06a6da7a5c00b6f2008c4394ef996e89d9c2595597be` |

## Citation

```bibtex
@misc{mathproofs2026c12sharp,
  author = {{Math Proofs project}},
  title = {Strong Cliques in Graphs without Twelve-Cycles},
  year = {2026},
  note = {Preprint, 15 December 2026, math-proofs PR \#189},
  url = {https://github.com/derekblair/math-proofs/pull/189}
}
```
