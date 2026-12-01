#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
S=$PWD
sha256sum -c SOURCE.sha256 >/dev/null
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
small(){
 node sumner-deficit16-order28-arithmetic.js
 node sumner-finite-bridge-inventories-through-gap-three.js
 for b in 7 8 9 10 11; do
  h=$((2*b-2))
  node sumner-order15-weighted-spine-mask.js "$b" "$h" 2 "$((b-1))" --residue |
   node sumner-order15-atlas-refine.js "$h" |
   tee "$W/atlas-$b.json"
  cmp "$W/atlas-$b.json" "RECEIPTS/atlas-$b.json"
 done
}
archive(){
 local m=$1
 mkdir "$W/$m"
 for f in DATA/"$m"/*.b64; do base64 -d "$f"; done > "$W/$m.tar.gz"
 (cd "$W"; grep "  $m.tar.gz$" "$S/ARCHIVES.sha256" | sha256sum -c -)
 tar -xzf "$W/$m.tar.gz" -C "$W/$m"
 if [[ "$m" == sole ]]; then
  bash "$W/$m/Peter-Sumner-Def16-Single14-Host53/replay.sh"
 elif [[ "$m" == tail ]]; then
  bash "$W/$m/REPLAY.sh"
 else
  bash "$W/$m/replay.sh"
 fi
}
multi(){
 base64 -d DATA/multi-input.gz.b64 > "$W/multi-input.gz"
 (cd "$W"; grep '  multi-input.gz$' "$S/ARCHIVES.sha256" | sha256sum -c -)
 gzip -dc "$W/multi-input.gz" | node sumner-deficit16-order28-multibranch.js | tee "$W/multi.json"
 cmp "$W/multi.json" RECEIPTS/multi.json
}
sole_group_control(){
 node sumner-deficit16-zero-inward-adaptive.js 14 --width=6 --sole > "$W/groups"
 base64 -d DATA/sole-groups.json.gz.b64 | gzip -dc > "$W/expected-groups"
 python3 - "$W/groups" "$W/expected-groups" <<'PY'
import json,sys
assert json.load(open(sys.argv[1]))==json.load(open(sys.argv[2]))
PY
 node sumner-deficit16-sole-outward-finite-verify.js 53 < "$W/groups" > "$W/base"
 python3 -c 'import json,sys; print(json.dumps(json.load(open(sys.argv[1]))["failed"]))' "$W/base" |
  node sumner-deficit16-sole-outward-finite-verify.js 53 7 --wider > "$W/wide"
 python3 - "$W/base" "$W/wide" <<'PY'
import json,sys
a,b=[json.load(open(p)) for p in sys.argv[1:]]
assert a['target']==b['target']==53 and a['total']==100879 and len(a['failed'])==b['total']==8 and not b['failed']
assert a['comparisons']+b['comparisons']==544807
print('SOLE GROUP CONTROL EXACT PASS')
PY
}
case "${1:-all}" in
small) small ;;
low|tail|sole) archive "$1" ;;
multi) multi ;;
sole-group-control) sole_group_control ;;
all) small; multi; archive low; archive tail; archive sole ;;
*) exit 2 ;;
esac
