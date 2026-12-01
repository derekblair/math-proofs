#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
S="$PWD"
sha256sum -c SOURCE.sha256 >/dev/null
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
arithmetic(){
 node sumner-deficit16-order27-arithmetic.js | tee "$W/arith.json"
 cmp "$W/arith.json" RECEIPTS/ARITHMETIC.json
 node sumner-finite-bridge-inventories-through-gap-four.js | tee "$W/census.json"
 cmp "$W/census.json" RECEIPTS/CENSUS.json
}
multi(){
 base64 -d DATA/multi-input.gz.b64 > "$W/multi-input.gz"
 (cd "$W"; grep '  multi-input.gz$' "$S/ARCHIVES.sha256" | sha256sum -c -)
 gzip -dc "$W/multi-input.gz" | node sumner-deficit16-order27-multibranch.js | tee "$W/multi.json"
 cmp "$W/multi.json" RECEIPTS/MULTI.json
}
positive() {
 node LOW/replay.js LOW/solver.js LOW/outward-literals.js | tee "$W/low.log"
 python3 - LOW/replay.log "$W/low.log" <<'PYVERIFY'
import json,sys
def receipt(path):
    lines=open(path,encoding='utf-8').read().splitlines()
    assert lines[-1]=='SUMNER-N27-HOST51-POSITIVE-AND-STRUCTURAL-EXACT-PASS'
    rows=[json.loads(line) for line in lines[:-1]]
    assert len(rows)==25
    rows[0].pop('node')
    shards={r['shard']: r for r in rows if 'shard' in r}
    assert sorted(shards)==list(range(22))
    return rows[0],rows[1],shards,rows[-1]
assert receipt(sys.argv[1])==receipt(sys.argv[2])
PYVERIFY
}
sole(){
 for f in DATA/sole/*.b64; do base64 -d "$f"; done > "$W/sole.tar.gz"
 (cd "$W"; grep '  sole.tar.gz$' "$S/ARCHIVES.sha256" | sha256sum -c -)
 tar -xzf "$W/sole.tar.gz" -C "$W"
 bash "$W/Peter-Sumner-Def16-Single14-Host51/replay.sh"
}
case "${1:-all}" in
 arithmetic) arithmetic ;;
 multi) multi ;;
 low) positive ;;
 sole) sole ;;
 all) arithmetic; multi; positive; sole ;;
 *) exit 2 ;;
esac
