#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$p"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT HUP INT TERM
for k in normal joint; do
 (
  cd "$p/$k"
  sha256sum -c SOURCE.sha256
  if [ "$k" = normal ]; then c=normal-residual.py; else c=s3-residual.py; fi
  {
    echo '$ python3 six-receiver.py pinned-low/control.py'
    python3 six-receiver.py "$p/pinned-low/control.py"
    printf '\n%s\n' "\$ python3 power-audit.py $c"
    python3 power-audit.py "$c"
  } >"$w/$k"
  diff -u REPLAY.log "$w/$k"
  cat "$w/$k"
 )
done
