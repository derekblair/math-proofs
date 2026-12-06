'use strict';
const fs=require('node:fs'), {opposite}=require('./incremental');
const [s,r,o]=process.argv.slice(2);
const seeds=fs.readFileSync(s,'utf8').trimEnd().split('\n').map(JSON.parse);
const rows=fs.readFileSync(r,'utf8').trimEnd().split('\n').map(JSON.parse);
for(const a of rows)if(a.status==='exterior'){
 const q=opposite(seeds[a.i-Number(o)],a.lines);
 console.log(JSON.stringify({i:a.i,...q}));
}
