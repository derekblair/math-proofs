#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
cat DATA/*.b64 | base64 -d >"$d/exact.tar.gz"
echo '13315cd1b12120538837441a7bb50dec177719876678eababe039410cb20033a  exact.tar.gz' | (cd "$d" && sha256sum -c -)
tar -xzf "$d/exact.tar.gz" -C "$d"
cp MANIFEST.sha256 "$d/reference"
(cd "$d" && cmp MANIFEST.sha256 reference && sha256sum -c MANIFEST.sha256 && python3 check.py)
