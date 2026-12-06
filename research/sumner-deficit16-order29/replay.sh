#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$PWD
case "$#:${1-}" in 0:|1:inward|1:single29|1:low29) ;; *) echo "usage: replay.sh [inward|single29|low29]" >&2; exit 2;; esac
sha256sum -c SOURCE.sha256
python3 join.py
if [ "$#" = 0 ] || [ "$1" = inward ]; then (cd INWARD && sh replay.sh); fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
for k in single29 low29; do
  if [ "$#" = 1 ] && [ "$1" != "$k" ]; then continue; fi
  cat "$root/DATA/$k/"*.b64 | base64 -d >"$d/$k.tar.gz"
  (cd "$d" && grep "  $k.tar.gz$" "$root/ARCHIVES.sha256" | sha256sum -c -)
  mkdir "$d/$k"
  if [ "$k" = single29 ]; then
    tar -xzf "$d/$k.tar.gz" --strip-components=1 -C "$d/$k"
  else
    tar -xzf "$d/$k.tar.gz" -C "$d/$k"
  fi
  (cd "$d/$k" && sha256sum -c SOURCE.sha256 && bash replay.sh)
done
