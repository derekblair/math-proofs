#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cp *.json *.md *.log *.js SHA256SUMS "$d/"
cat DATA/stage2-*.txt >"$d/stage2.js"
cd "$d"; sha256sum -c SHA256SUMS
node --max-old-space-size=768 stage1.js >stage1-fresh.json
node -e 'if(JSON.stringify(require("./stage1-fresh.json"))!==JSON.stringify(require("./STAGE1.json")))throw Error("stage1")'
HALL1=1 HALL6=1 RUN7=1 node --max-old-space-size=768 stage2.js >stage2-fresh.log
node -e 'const f=require("fs"),a=f.readFileSync("stage2-fresh.log","utf8");for(const k of ["FEEDBACK6","FEEDBACK7"]){const r=a.split("\n").find(x=>x.startsWith(k+" "));if(!r||JSON.stringify(JSON.parse(r.slice(k.length+1)))!==JSON.stringify(require("./"+k+".json")))throw Error(k)}'
node structural-check.js | cmp - STRUCTURAL-REPLAY.json
node rotation-control.js | cmp - ROTATION-REPLAY.log
node join-check.js | cmp - JOIN-REPLAY.log
echo 'exact strict-three order-14 25-host cohort replay verified'
