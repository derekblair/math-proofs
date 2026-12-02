#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in shard.cpp shard-fixedc8.cpp order23-reference.cpp driver.py snapshot.py tail.py tail_chain.py controls.sh tail_control.sh tail_control19.sh verify_final.sh FINAL_SOURCE.sha256; do cp "$f" "$tmp/"; done
tar -xzf evidence.tar.gz -C "$tmp"
bash "$tmp/verify_final.sh" > "$tmp/replay.log"
cmp FINAL24_AUDIT.log "$tmp/replay.log"
tail -3 "$tmp/replay.log"
