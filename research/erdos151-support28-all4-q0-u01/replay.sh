#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
unset LIMIT ROW DUMP BUDGET
export here scratch
for u in 0 1; do
  node "q0-u$u-profiles.js" | tail -1 | diff -u "PROFILES-$u.json" -
  N=169; if [[ $u = 1 ]]; then N=145; fi
  seq 0 $((N-1)) | sed "s/^/$u:/" | xargs -P "${JOBS:-4}" -I '{}' bash -ec 'u=${1%:*}; i=${1#*:}; ROW="$i" LIMIT=400000 DUMP="$scratch/shell-$u-$i.json" node "$here/q0-u$u-shell.js" "$here/PROFILES-$u.json" >"$scratch/shell-$u-$i.log"' _ '{}'
  cat "$scratch/shell-$u-"*.log | sort -n | diff -u "SHELL-$u.log" -
  U=$u DUMP="$scratch/survive-$u.jsonl" node q0-u01-attachments.js "$scratch/shell-$u-"*.json | diff -u "ATTACHMENTS-$u.log" -
done
# Survivor words are deterministic but their input graph order is not mathematically significant.
sort U0-SURVIVORS.jsonl >"$scratch/EXPECTED-U0"
sort "$scratch/survive-0.jsonl" | diff -u "$scratch/EXPECTED-U0" -
! test -s "$scratch/survive-1.jsonl"
for f in 8 10; do node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"; done
(cd "$scratch"; sha256sum -c "$here/ATLAS.sha256")
node anchor-terminal.js "$scratch" | diff -u ANCHOR.log -
echo "PASS all u=0 and u=1 shells, attachments, and all-chord anchor terminal"
