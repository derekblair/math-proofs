#!/bin/sh
# Optional verification of the ten predecessor source archives.
# Usage: sh replay-predecessors.sh /absolute/archive/directory [--check-only]
set -eu
[ "$#" -eq 1 ] || [ "$#" -eq 2 ]
case "$1" in /*) ;; *) echo 'supply an absolute archive directory' >&2; exit 2;; esac
archives=$1
mode=${2:-}
case "$mode" in ''|--check-only) ;; *) exit 2;; esac
cd "$(dirname "$0")"
base=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
while read -r digest name label; do
  archive="$archives/$name"
  printf '%s  %s\n' "$digest" "$archive" | sha256sum -c -
  tar -xOf "$archive" INDEPENDENT.log | cmp - "$base/PREDECESSORS/$label.log"
  if [ "$mode" != --check-only ]; then
    sub="$d/$label"
    mkdir "$sub"
    tar -xzf "$archive" -C "$sub"
    sh "$sub/replay.sh"
    rm -rf "$sub"
  fi
done < PREDECESSOR-ARCHIVES.txt
