# Hasse-treedepth hardness for counting linear extensions

[Paper (9 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/HasseTreedepth/Main.lean) · [Proof map](../../lean/docs/hasse-treedepth.md) · [Verification](../../VERIFY-191.md) · [Research note](../../research/reports/2026-11-29-hasse-treedepth-hardness/README.md)

Let $G$ be a finite simple graph on $n$ vertices and let $r\ge1$. For every prime $p$ there is a poset $P_p$ with the following properties.

* $G$ has an equitable $r$-coloring if and only if some prime $p$ with $D<p\le(32(D+1))^4$ does not divide the number of linear extensions of $P_p$. Here $D\le(n+r+1)^4$.
* $P_p$ has at most $(n+r+2)^4(p+1)$ elements and height at most $3r+9$.
* If $G$ has treedepth at most $d$, the cover graph of $P_p$ has treedepth at most $r\max(d,r-1)+2r+6$.

Lean proves all three. So deciding whether $G$ has an equitable $r$-coloring takes polynomially many counting queries, each with cover-graph treedepth and height bounded by a function of $d+r$. Fellows et al. reduce Multicolored Clique to Equitable Coloring instances whose treedepth is at most the number of colors plus three; Lean proves this reduction too, with five repairs listed in §6 of the paper. Together, exact linear-extension counting is not fixed-parameter tractable in the treedepth of the cover graph plus the height unless FPT = W[1]. Lean derives this relative to a cost model (`HasseTreedepth.Param.fpt_of_w1`), with W[1] defined through weighted circuit satisfiability. A concrete machine model, the tree machine, satisfies the laws of the cost model. The queries are built by explicit functions, and their polynomial running time is proved from the laws. Lean also proves the reduction from Clique to Multicolored Clique. Toward the one cited hypothesis, the W[1]-hardness of Clique, Lean now formalizes the weft-one normal form of Downey and Fellows (`WeftOne.lean`, `prof_output`): every well-formed weft-one circuit of depth at most `d` has a bounded-size normal form computing its output. The construction of a Clique instance from this normal form is the part still cited. See the [remaining gaps](../../VERIFY-191.md#remaining-gaps).

The note's poset first used Claims 14–15 of Eiben, Ganian, Kangas and Ordyniak as a black box for a larger construction. Here the residue of the extension count modulo $p$ is proved directly for the compressed poset. The height bound $3r+9$ improves the note's $3r+11$.

## Lean statement

```lean
import MathProofs.HasseTreedepth

open HasseTreedepth Finset in
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r d : ℕ) (hr : 0 < r) (hd : TreedepthLE G.Adj d) :
    ((∃ c : V → Fin r, Equitable G c) ↔
        ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ cutoff (redBase G r) ∧
          ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p))) ∧
      redBase G r ≤ (Fintype.card V + r + 1) ^ 4 ∧
      ∀ p : ℕ, IsStrictOrder (RedPoset G r p) (redLt G r p) ∧
        TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) ∧
        HeightLE (redLt G r p) (3 * r + 9) ∧
        Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1) :=
  hasseTreedepth_reduction G r hr hd
```

## Rebuilding the paper

The source is LaTeX for Tectonic and uses only packages in its cached bundle. Two fresh builds with Tectonic 0.17.0 and a fixed timestamp produced identical PDFs. From this directory, let `S` be a fresh absolute scratch directory on the project volume. `LOCK` may name the build lock of the local machine.

```bash
set -euo pipefail
src="$PWD"
exec 9< "${LOCK:-/tmp/math-lean-build.lock}"
flock -x 9
export SOURCE_DATE_EPOCH=1797379200
export FONTCONFIG_FILE="$S/fonts.conf"
printf '%s\n' '<fontconfig/>' > "$FONTCONFIG_FILE"
for run in one two; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  (cd "$S/$run" && tectonic --only-cached --untrusted --keep-logs paper.tex)
  pdfinfo "$S/$run/paper.pdf" > /dev/null
done
cmp "$S/one/paper.pdf" "$S/two/paper.pdf"
cmp "$S/one/paper.pdf" "$src/paper.pdf"
sha256sum "$src/paper.tex" "$src/paper.pdf"
exec 9<&-
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `d644e11843981c93c08ae13732caf9af563fb2b55dd91fdf1d74531d795e2594` |
| [paper.pdf](paper.pdf) | `0f5b21162bbb2a04a941661bddd14e7a46ae502c603921a297dcdfc628eec3a4` |

## Citation

```bibtex
@misc{mathproofs2026hassetreedepth,
  author = {{Math Proofs project}},
  title = {Hasse-Treedepth Hardness for Counting Linear Extensions},
  year = {2026},
  note = {Preprint, 17 December 2026, math-proofs PR \#191},
  url = {https://github.com/derekblair/math-proofs/pull/191}
}
```
