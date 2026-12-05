'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const hs=[[2,3],[3,4,5,6,10],[0,1,2,3,4,5,6,7,9,11]];
const E=[[0,1],[0,2],[1,2]];
const RP=[["empty",0,0],["1:0",1,0],["1:0,1:0",2,0],["1:0,1:0,1:0",3,0],["1:0,1:0,1:0,1:0",4,0],["1:0,1:0,2:1",4,1],["1:0,1:0,3:2",5,2],["1:0,1:0,4:4",6,4],["1:0,2:1",3,1],["1:0,3:2",4,2],["1:0,4:3",5,3],["1:0,4:4",5,4],["2:1",2,1],["2:1,2:1",4,2],["3:2",3,2],["4:3",4,3],["4:4",4,4],["5:5",5,5]];
const pairs=E.concat([[0,0],[1,1],[2,2]]).sort(([a,b],[c,d])=>a-c||b-d);
function count(S){
 const d0=[0,0,0];for(let j=0;j<3;j++)if(S[j]===3)for(const i of E[j])d0[i]++;
 const x=S.filter(x=>x===3).length,k=S.filter(x=>x===1).length;
 if(x>2)return 0;
 let count=0;
 for(let a=0;a<=3;a++)if(!a||S[0]===0)
 for(let b=0;b<=3;b++)if(!b||S[1]===0)
 for(const [,c,d] of S[2]===0?RP:[RP[0]]){
  const h=d0.map((z,j)=>z+(j<2?a:0)+(j!==1?b:0)+(j!==0?c:0));
  function walk(left,first){
   if(h.every((z,j)=>hs[j].includes(z)))count+=1+Math.max(0,left-3);
   for(let i=first;i<6*left;i++){
    const r=Math.floor(i/6),[u,v]=pairs[i%6];
    h[u]++;h[v]++;
    if(h[u]<=hs[u].at(-1)&&h[v]<=hs[v].at(-1)) {
     // The next path key stays >= this one, but the global maximum length
     // depends on how much of the original budget has now been spent.
     walk(left-r-1,i);
    }
    h[u]--;h[v]--;
   }
  }
  if(x+d>=k)walk(x+d-k,0);
 }
 return count;
}
const all=new Map();
for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
 const S=[a,b,c];
 // At most three high arcs overall; the degree-nine slot rigidity forbids all three.
 // Negative residual budget has no realizations (exclude before the recursive test).
 all.set(S.join(''),count(S));
}
const rows=new Map(), raw=fs.readFileSync(0,'utf8');
for(const line of raw.split('\n')){
 let m=line.match(/^9-10-11 statuses (\d{3}) packet mode ([01]) raw (\d+) .* unique (\d+) sha256 ([a-f0-9]{64})$/);
 if(m){const R=rows.get(m[1])||{};assert.equal(R['p'+m[2]],undefined);R['p'+m[2]]=[Number(m[3]),Number(m[4]),m[5]];rows.set(m[1],R);continue;}
 m=line.match(/^9-10-11 statuses (\d{3}) fixed-exception signed-isomorphism reps (\d+)$/);
 if(m){const R=rows.get(m[1])||{};assert.equal(R.reps,undefined);R.reps=+m[2];rows.set(m[1],R);continue;}
 m=line.match(/^9-10-11 statuses (\d{3}) completion mode ([01]) (\{.*\})$/);
 if(m){const R=rows.get(m[1])||{};assert.equal(R['c'+m[2]],undefined);R['c'+m[2]]=JSON.parse(m[3]);rows.set(m[1],R);}
}
const full=process.env.FULL==='1';if(full)assert.equal(rows.size,64);
let sk=0, signed=0,reps=0,C=[0,0], max=0;
for(const [K,V] of rows){
 if(!V.p0||!V.p1||!V.c0||!V.c1){if(full)assert.fail(K);else continue;}
 assert.equal(V.p0[0],all.get(K),K);assert.deepEqual(V.p0,V.p1,K);
 for(const j of [0,1]){const W=V['c'+j];assert.equal(W.cap,0,K);assert.equal(W.whole,0,K);C[j]+=W.nodes;max=Math.max(max,W.max);}
 sk+=V.p0[0];signed+=V.p0[1];reps+=V.reps;
}
if(full)for(const j of [0,1])assert(raw.includes('Fano flag positive signed typed-completion passes mode '+j));
console.log(JSON.stringify({statuses:rows.size,sk,signed,reps,C,max,totalRaw:[...all.values()].reduce((a,b)=>a+b,0)}));
