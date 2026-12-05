#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
j="$base/../tokushige-k11-joint-fibers"
c="$base/../tokushige-k11-balanced-coarsening"
d="$base/../tokushige-k11-double-singleton"
prev="$base/../tokushige-k11-whole-residual-retally"
orth="$base/../tokushige-k11-shared-orthogonal-multiway-transfers"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
tar -xzf "$prev/witness.tar.gz" HARD.tsv
python3 "$j/known.py" "$j/conditional-shapes.tsv" "$j/SAFE-NEW.tsv" >known.log
args=(known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv")
python3 "$prev/union-builder.py" "$orth" "$prev"
python3 "$base/negative-mode.py"
for j in three three-literal; do
 ORTHOGONAL="$orth/orth.tsv" node "union-$j.js" HARD.tsv "${args[@]}" > hard.log 2> HARD-NEG.tsv
 diff -u "$prev/HARD.log" hard.log
 diff -u "$base/HARD-NEG.tsv" HARD-NEG.tsv
done
node "$base/literal.js" "$base/SINGLETON.tsv" "${args[@]}" singletons > SINGLETON-COLD.log
node "$base/literal.js" "$base/TINY.tsv" "${args[@]}" direct > TINY-COLD.tsv
node "$base/literal.js" "$base/OTHER.tsv" "${args[@]}" roster > OTHER-ROSTER.tsv
for s in SINGLETON-COLD.log TINY-COLD.tsv OTHER-ROSTER.tsv; do diff -u "$base/$s" "$s"; done
python3 "$base/validate.py" "$prev/REMAINING.tsv" > scope.log 2> remaining.tsv
diff -u "$base/SCOPE.log" scope.log
diff -u "$base/REMAINING.tsv" remaining.tsv
