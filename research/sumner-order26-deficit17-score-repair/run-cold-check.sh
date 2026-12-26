#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$p"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
base64 -d certificate.tar.gz.b64 > "$d/bundle.tar.gz"
printf '%s  %s\n' 13d0a7f39e1c9e9f62caa3c86df87cde8898104a44725d7f59189fd25f41180e "$d/bundle.tar.gz" | sha256sum -c -
tar -xzf "$d/bundle.tar.gz" -C "$d" --strip-components=1
cd "$d"
for f in "$p"/*; do
  n=$(basename "$f")
  case "$n" in
    SCORESPLIT.md) cmp "$f" Peter-Sumner-D17-N26-ScoreSplit/PROOF.md ;;
    README.md|run-cold-check.sh|certificate.tar.gz.b64|SOURCE.sha256) ;;
    *) cmp "$f" "$n" ;;
  esac
done
bash replay.sh
