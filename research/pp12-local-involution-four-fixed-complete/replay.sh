#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 restore.py "$t/reconstructed"
for x in pack0 pack5 remaining; do
 echo "replaying $x"
 p="$t/reconstructed/$x"; mkdir "$p/tmp"
 (cd "$p"; TMPDIR="$p/tmp" sh replay.sh)
done
