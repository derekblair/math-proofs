'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const load=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const adm=(f,d)=>load(f).types.filter(x=>x.maxThreshold==='inf'||x.maxThreshold>d).map(x=>x.adj);
const [dir,prior]=process.argv.slice(2);
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
for(const [f,d,n] of [[8,0,7],[8,2,7],[9,0,53]]){
 const X=adm(dir+'/ATLAS-'+f+'.log',d);
 assert.equal(X.length,n);
 if(f===8)for(const row of X){
  const ds=row.map(pop),h=ds.filter(x=>x===4).length,l=ds.filter(x=>x===2).length;
  assert(h===0||h===2);
  assert(l>=h);
  const high=ds.reduce((s,x,i)=>s|(x===4?1<<i:0),0);
  const low=ds.reduce((s,x,i)=>s|(x===2?1<<i:0),0);
  for(let i=0;i<8;i++)if(high>>i&1){
   assert.equal(row[i]&high,0);
   assert(pop(row[i]&low)>=2);
   if(pop(row[i]&low)===4)assert.equal(l,6);
  }
 }
 assert.deepEqual(X,adm(prior+'/ATLAS-'+f+'.log',d));
 console.log('same signed support-27/28 atlas at degree',f,'delta',d,'types',n);
}
