#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 envelope.py | diff -u ENVELOPE.log -
bin="$(mktemp)"
trap 'rm -f "$bin"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra -Werror factor.cpp -o "$bin"
"$bin" | diff -u REPLAY.log -
