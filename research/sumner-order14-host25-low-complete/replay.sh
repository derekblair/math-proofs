#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
baseline="$root/../sumner-order14-host25-checkpoint/low25.js"
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$root"
cp *.json *.md *.log *.js *.b64 SHA256SUMS "$d/"
cat DATA/feedback-wide-*.txt >"$d/feedback-wide.js"
cd "$d"; base64 -d FULL-COMPACT-ROSTER.json.gz.b64 >FULL-COMPACT-ROSTER.json.gz
sha256sum -c SHA256SUMS
node gather-patch.js "$baseline" >gather.js
node --max-old-space-size=768 gather.js >gather.json
node -e 'const f=require("fs"),z=require("zlib");if(JSON.stringify(require("./gather.json"))!==JSON.stringify(JSON.parse(z.gunzipSync(f.readFileSync("FULL-COMPACT-ROSTER.json.gz")))))throw Error("gather")'
HALL1=1 node --max-old-space-size=768 feedback-wide.js >feedback.log
node -e 'const f=require("fs");const a=f.readFileSync("feedback.log","utf8").split("\n");for(const [tag,p] of [["STRUCTURAL","KNOWN-SKIPS"],["PHASE1","PHASE1"],["PHASE2","PHASE2"]]){const r=a.find(x=>x.startsWith(tag+" "));if(!r||JSON.stringify(JSON.parse(r.slice(tag.length+1)))!==JSON.stringify(require("./"+p+".json")))throw Error(tag)}'
node -e 'process.stdout.write(JSON.stringify(require("./PHASE2.json").left))' >residual-20.json
node structure-check.js residual-20.json >structure.json
node -e 'if(JSON.stringify(require("./structure.json"))!==JSON.stringify(require("./STRUCTURAL-REPLAY.json")))throw Error("structure")'
node rotation-control.js | cmp - ROTATION-REPLAY.log
node join-check.js | cmp - JOIN-REPLAY.log
echo 'exact low order-14 25-host cohort replay verified'
