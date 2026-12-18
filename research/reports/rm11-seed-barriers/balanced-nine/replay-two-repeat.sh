#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-c++}
# Set EXTRA_CXXFLAGS=-march=native for a hardware-popcount replay.
# Intentional split allows a caller-supplied list of compiler options.
read -r -a extra <<< "${EXTRA_CXXFLAGS:-}"
"$cxx" -O3 "${extra[@]}" -std=c++20 -Wall -Wextra -Werror "$here/first-odd-orbits.cpp" -o "$tmp/a"
"$cxx" -O3 "${extra[@]}" -std=c++20 -Wall -Wextra -Werror "$here/two-repeat-signed.cpp" -o "$tmp/b"
for row in '0003033f 0' '000f8117 8000' '0003035f 20200' '0003059f 80' '00031557 1440' '00178117 8000'; do
  read -r s n <<< "$row"
  PRINT_ORBITS=1 "$tmp/a" "$s" "$n" | awk 'NF==3&&$1~/^[0-9a-f]+$/&&length($1)==8{print $1}' | sort -u > "$tmp/roster"
  mapfile -t roster < "$tmp/roster"
  "${tmp}/b" "$s" "$n" "${roster[@]}"
done
