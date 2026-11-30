#!/usr/bin/env bash
set -euo pipefail
main=$(realpath "$1")
r=$(realpath "$2")
l=$(realpath "$3")
g=$(realpath "$4")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
chk(){ test "$(sha256sum "$1" | cut -d' ' -f1)" = "$2"; }
chk "$r" 4e762f033a40ee711edcf0039b32fb54e60e85187ff774cf82a01ce15c2d62a1
chk "$l" 2171cf6803fbd28f1b18188f7160a230be95b76485b049f4e7129a01cafc7748
chk "$g" 11fb9cf025851c77a34f03cb4593378deeb05c0a58e859cf15827b83879f984f
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
"${CXX:-g++}" -I "$main" -O3 -std=c++20 anti-width.cpp -o "$d/anti"
"$d/anti" "$r" "$l" | diff -u ANTI-EDGE.log -
"$d/anti" "$r" "$g" | diff -u ANTI-JUMP.log -
