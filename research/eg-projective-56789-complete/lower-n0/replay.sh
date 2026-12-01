#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
run() {
  log="$1"; shift
  python3 "$@" > "$tmp/$log"
  diff -u "$log" "$tmp/$log"
  tail -n 1 "$tmp/$log"
}
run n0-single-focus.log n0_single_focus.py
run focused-5.log n0_quota_focus.py 5 0 1
for q in 6 7 8; do run "quota-$q.log" n0_quota_trie.py "$q" 0 1; done
