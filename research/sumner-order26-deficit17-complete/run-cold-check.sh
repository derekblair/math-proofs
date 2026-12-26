#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$p"; sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
base64 -d certificate.tar.gz.b64 > "$d/bundle.tar.gz"
printf '%s  %s\n' "$(cat CERTIFICATE.hash)" "$d/bundle.tar.gz" | sha256sum -c -
tar -xzf "$d/bundle.tar.gz" -C "$d"
cd "$d"
for n in THEOREM.md REPLAY.log coverage.py; do cmp "$p/$n" "$n"; done
cmp "$p/ENDGAME.md" Peter-Sumner-D17-N26-ScaffoldEndgame/PROOF.md
bash replay.sh "$@"
