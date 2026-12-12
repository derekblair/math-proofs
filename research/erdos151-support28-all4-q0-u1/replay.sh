#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname "$0")"
sha256sum -c SOURCE.sha256
unset LIMIT ROW DUMP
node q0-u2-profiles.js | tail -1 | diff -u PROFILES.json -
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
LIMIT=400000 DUMP="$scratch/shell.json" node q0-u2-shell.js PROFILES.json | diff -u REPLAY.log -
node q0-u2-attachments.js "$scratch"/shell.json | diff -u ATTACHMENTS.log -
node - <<'JS'
const a=require('node:assert/strict'),f=require('node:fs');
const R=f.readFileSync('REPLAY.log','utf8').trim().split('\n');
a.equal(R.length,112);
let k=0;for(const [i,r] of R.entries()){a.equal(Number(r.split(' ')[0]),i);const v=JSON.parse(r.slice(r.indexOf('{')));a.equal(v.overflow,false);k+=v.sealed;}
a.equal(k,524);
const c=JSON.parse(f.readFileSync('ATTACHMENTS.log','utf8'));
a.deepEqual(c,{shells:524,isolates13:255,isolates14:33,isolates15:1,leaves:100,regular:135,negativeBalance:135,nodes:0,possible:0});
console.log('PASS u=2 shell and all visible-attachment contradictions');
JS
