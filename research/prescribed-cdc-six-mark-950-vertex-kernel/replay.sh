#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O2 -o "$tmp/producer" producer.cpp
"${CXX:-g++}" -std=c++20 -O2 -o "$tmp/independent" independent.cpp
"$tmp/producer" 5 2 | diff -u CENSUS.log -
"$tmp/independent" 5 2 | diff -u CENSUS.log -
"${LEAN:-lean}" Anchor.lean | diff -u LEAN.log -
