#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check-collisions.py
node sumner-stable-sector-inventory.js
p=$(mktemp)
trap 'rm -f "$p"' EXIT
node inventory-through-22.js > "$p"
node - "$p" <<'JS'
const assert=require('assert');
const data=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
for(const [n,d,s,q] of [[20,9,1146608n,1423471n],[22,10,5942175n,7365649n]]){
 const r=data.find(x=>x.n===n);
 const got=BigInt(r.exact[d]), all=r.exact.slice(d).reduce((s,x)=>s+BigInt(x),0n);
 assert.strictEqual(got,s);assert.strictEqual(all,q);
 console.log(n,d,got.toString(),all.toString());
}
JS
bash atlas-control.sh
if [[ "${1:-}" == --full ]]; then node sumner-order20-n-minus-eleven-replay.js; fi
