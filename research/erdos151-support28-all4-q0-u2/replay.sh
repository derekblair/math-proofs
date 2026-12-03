#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname "$0")"
sha256sum -c SOURCE.sha256
unset LIMIT ROW DUMP
node q0-u3-profiles.js | tail -1 | diff -u PROFILES.json -
LIMIT=200000 node q0-u3-shell.js PROFILES.json | diff -u REPLAY.log -
node - <<'JS'
const a=require('node:assert/strict'),l=require('node:fs').readFileSync('REPLAY.log','utf8').trim().split('\n'),f=[0,0,1,2,4,5,7];
a.equal(l.length,65);
const vals=l.map((r,i)=>{a.equal(Number(r.split(' ')[0]),i);const j=r.indexOf('{'),v=JSON.parse(r.slice(j));a.equal(v.overflow,false);if(v.sealed){const d=JSON.parse(r.slice(r.indexOf('['),j).trim());a(d.reduce((s,x)=>s+f[x],0)<=48);a.equal(v.delta0,v.sealed);}return v;});
a.equal(vals.reduce((x,v)=>x+v.sealed,0),10);console.log('PASS all 65 u=3 shells; only the contradicted Z-isolate case remains');
JS
