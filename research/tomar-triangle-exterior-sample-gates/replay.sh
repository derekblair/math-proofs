#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base=../tomar-triangle-exterior-exact-cover
node check_gates.js "$base"/SEEDS.jsonl "$base"/SAMPLE.jsonl | diff -u MATCHED-GATES.log -
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
(cd "$w"; python3 "$OLDPWD/pg33_fixture.py")
node check_gates.js "$w"/PG-SEED.jsonl "$w"/PG-SAMPLE.jsonl | diff -u PG-GATES.log -
