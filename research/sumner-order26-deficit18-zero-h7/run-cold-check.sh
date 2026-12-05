#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$p"; sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
base64 -d certificate.tar.gz.b64 >"$d/bundle.tar.gz"
printf '%s  %s\n' 877728af7471109efdd11d5b14f18714e0aefb4c572d18c506653c2cdce4619f "$d/bundle.tar.gz" | sha256sum -c -
tar -xzf "$d/bundle.tar.gz" -C "$d" --strip-components=1
cd "$d"
for n in PROOF.md check.py classify-visible-queue4.py GROUPS-H7.json; do cmp "$p/$n" "$n"; done
bash replay.sh "$@"
