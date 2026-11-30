#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
dest="${1:?provide a fresh output directory with room for streaming exact partition receipts}"
mkdir "$dest"
dest="$(cd "$dest" && pwd)"
cd "$dest"
cp "$source_dir"/{*.py,*.cpp,*.inc,terminal.tsv} .
for b in local4 nonchain-projected nonchain-signature-maximum nonchain-chamber-stream literal-pair-fused-nonchain; do
  "${CXX:-g++}" -O3 -std=c++17 "$b.cpp" -lgmpxx -lgmp -o "$b"
done
python3 generate-types.py
for spec in "9 0123 29" "10 0132 28"; do
  read -r s p limit <<< "$spec"
  ./local4 < "input-$s.txt" > "pairs-$s.txt"
  ./nonchain-projected "pairs-$s.txt" "${p:0:1}" "${p:1:1}" "${p:2:1}" "${p:3:1}" < "input-$s.txt" > "nonchain-$s-$p.signatures"
  ./nonchain-signature-maximum "input-$s.txt" "nonchain-$s-$p.signatures" 1000000 0 | tee "max-$s"
  grep -q " max $limit .* capped 0 " "max-$s"
  python3 nonchain-project-audit.py "$s" "$p"
done
while read -r s p a b expected; do
  [[ "$s" == shape ]] && continue
  if [[ "${2:-full}" == smoke && "$a" -ne 100 ]]; then continue; fi
  f="$s-$p-$a-$b"
  printf 'start %s\n' "$(date -u +%FT%TZ)" > "$f.status"
  ./nonchain-chamber-stream "input-$s.txt" "nonchain-$s-$p.signatures" 150000000 8 "$p" 0 1 100019 "$a" "$b" 1 2>"$f.census" |
    tee "$f.inputs" | ./literal-pair-fused-nonchain emit >"$f.witnesses" 2>"$f.literal"
  printf 'exit 0 at %s\n' "$(date -u +%FT%TZ)" >> "$f.status"
  python3 audit-nonchain-working.py "$f.status"
  actual_line="$(sed -E -n '1{s/[^0-9]+/ /g;s/^ //;p;}' "$f.ok") $(sed -n '2s/ .*//p' "$f.ok") $(sed -n '3s/ .*//p' "$f.ok")"
  [[ "$actual_line" == "$expected" ]] || { echo "Mismatch: $f"; exit 5; }
done < terminal.tsv
