# Strong cliques in graphs without even cycles

[Paper (5 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/EvenCycleSharp/Main.lean) · [Proof map](../../lean/docs/even-cycle-sharp.md) · [Verification](../../VERIFY-192.md)

For every integer $k\ge4$ and every
$\Delta\ge7(k-1)-\max(1,\lfloor(k-1)/100\rfloor)$, the maximum size of a strong
clique in a finite simple graph of maximum degree at most $\Delta$ containing
no cycle of length $2k$ is **$(2k-1)(\Delta-k+1)=(2k-1)\Delta-\binom{2k-1}{2}$**.
The proof gives the same formula for every $k\ge3$ already from the general
threshold $f(k)$, which is $4k-2$ for $k\le9$ and $\lfloor22k/5\rfloor-4$ for
$k\ge10$. The thresholds are sufficient; their optimality is open in this
argument.

A strong clique is a set of edges such that any two disjoint members have an
edge of the host joining their endpoints. Cycles with chords are forbidden as
well. Attach $\Delta-2k+2$ private leaves to each vertex of a complete graph
on $2k-1$ vertices. Every edge has a core endpoint, so all edges form a strong
clique. Every cycle stays inside the $2k-1$ vertex core.

This is the large-degree form of Conjecture 7 of Cames van Batenburg, Kang and
Pirot. The statement as printed is false at the boundary $\Delta=2k-2$ by the
[one-chord counterexample family](../even-cycle-strong-clique/); the closest
prior upper bound, $(2k-1)\Delta+(2k-1)^2$ for every $\Delta\ge1$, is due to
Cho, Choi, Kim and Park. The [original dossier](../../research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/)
proves the denominator-100 cutoff directly and replays it end to end in one
Lean stream; the library proof here instead specializes the
[general even-cycle result](../../research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/)
at arbitrary $k$, which implies every cutoff written in the dossier.

## Lean statements

```lean
import MathProofs.EvenCycleSharp

example (k Δ : ℕ) (hk : 4 ≤ k)
    (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  EvenCycleSharp.sharp_hundred k Δ hk lo

example (k Δ : ℕ) (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  EvenCycleSharp.sharp k Δ hk lo
```

## Rebuilding the paper

The diagram is part of the TeX source. The paper is LaTeX with Latin Modern
fonts, built here with Tectonic 0.17.0 in untrusted mode from a local copy of
its file bundle. Two fresh builds with a fixed timestamp produced identical
PDFs, also identical to the committed file. From this directory, let `S` be a
fresh absolute scratch directory on the project volume, `T` the Tectonic
executable and `C` a cached bundle directory for `TECTONIC_CACHE_DIR`.

```bash
set -euo pipefail
src="$PWD"
exec 9< "${LOCK:-/tmp/math-lean-build.lock}"
flock -x 9
export SOURCE_DATE_EPOCH=1797465600
for run in one two; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  printf '%s\n' '<fontconfig/>' > "$S/$run/fonts.conf"
  (cd "$S/$run" && FONTCONFIG_FILE="$S/$run/fonts.conf" TECTONIC_CACHE_DIR="$C" \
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
| [paper.tex](paper.tex) | `fa69d731e7a655bc822c4c4b6e8334426f2e7f6bff3b6c6845b9358223b272b1` |
| [paper.pdf](paper.pdf) | `011948aee574d98df08bd9d3e1ea57ca694721de3aa09b7d41915c3f8e4068fd` |

## Citation

```bibtex
@misc{mathproofs2026evencyclesharp,
  author = {{Math Proofs project}},
  title = {Strong Cliques in Graphs without Even Cycles},
  year = {2026},
  note = {Preprint, 16 December 2026, math-proofs PR \#192},
  url = {https://github.com/derekblair/math-proofs/pull/192}
}
```
