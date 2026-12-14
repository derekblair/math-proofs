# Subquadratic exact rooted traces from adjacency after sparse graph edits

[Paper](paper.pdf) · [Source](paper.tex) · [Lean](../../lean/MathProofs/SparseEditRootedTraces.lean) · [Proof map](../../lean/docs/sparse-edit-rooted-traces.md) · [Verification](../../VERIFY-156.md)

A vertex-transitive base is hidden by a bounded number of edits. Compute all vertex-rooted cyclically nonbacktracking counts through logarithmic length from the observed adjacency lists. Fixed edit budgets and fixed short thresholds give near-linear time under any one of three promises.

* All edits have one sign, possibly unknown.
* Each insertion has a short cycle witness and the base has no such cycle. Shared insertions are allowed.
* A strict majority retain the base short profile and both ends of every insertion differ from it.

The arithmetic step uses columns of two sparse transition matrices. If plausible restorations give conflicting answers, querying one vertex in the observed graph settles a match. A single tournament works even when the edit counts are given only as upper bounds.

The output consists of rooted words. The paper does not identify those words with simple cycles at unrestricted lengths. Section 7 compares with explicit balanced half tables. This comparison and the sample graph constructions are written arguments outside the Lean headline.

## PDF reproduction

The source is standalone plain TeX. From this folder, with `WORK` a scratch directory on the project volume, use pdfTeX in initialization mode and the installed Computer Modern fonts.

```bash
set -euo pipefail
exec 9>>/tmp/dominic-lean-build.lock
flock 9
df -h / "$WORK"
test "$(df --output=avail -B1 / | tail -n1)" -gt 107374182400
out=$(mktemp -d "$WORK/paper.XXXXXX")
cp paper.tex "$out/"
(
  cd "$out"
  SOURCE_DATE_EPOCH=1797163200 FORCE_SOURCE_DATE=1 \
    pdftex -ini -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
)
cmp paper.pdf "$out/paper.pdf"
pdfinfo "$out/paper.pdf"
sha256sum paper.tex "$out/paper.pdf"
flock -u 9
```

The source date, TeX engine, plain format, hyphenation data and fonts can affect PDF bytes. The verification receipt records the checked version and hashes.
