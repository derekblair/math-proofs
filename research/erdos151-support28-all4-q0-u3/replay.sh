#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname "$0")"
sha256sum -c SOURCE.sha256
unset LIMIT ROW DUMP
node q0-u4-profiles.js | tail -1 | diff -u PROFILES.json -
LIMIT=200000 node q0-u4-shell.js PROFILES.json | diff -u REPLAY.log -
node - <<'JS'
const a=require('node:assert/strict'),l=require('node:fs').readFileSync('REPLAY.log','utf8').trim().split('\n');
a.equal(l.length,27);
const vals=l.map((r,i)=>{a.equal(Number(r.split(' ')[0]),i);let v=JSON.parse(r.slice(r.indexOf('{')));a.equal(v.overflow,false);return v;});
a.equal(vals.reduce((x,v)=>x+v.nodes,0),177783);a.equal(vals.reduce((x,v)=>x+v.sealed,0),3);a.equal(vals[22].sealed,3);
console.log('PASS all 27 u=4 shells; only the contradicted degree profile remains');
JS
