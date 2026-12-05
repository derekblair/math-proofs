#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
geng="$1"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for src in check cover; do
    "${CXX:-g++}" -std=c++20 -O3 "$src.cpp" -o "$tmp/$src"
    { 
      "$geng" -C -d4 -D8 11 22:24 | "$tmp/$src"
      "$geng" -C -d4 -D8 11 25:26 | "$tmp/$src"
      "$geng" -C -d4 -D8 12 24:26 | "$tmp/$src"
    } | diff -u INDEPENDENT.log -
done
